/*
 * Second carry-transducer program, written without reading
 * carry_transducer.c.
 *
 * Modes:
 *   - outer:     Single (base, period, ov_mask) outside-in outer reachability
 *                for OUTER_PROP and all periodic OUTER_SYM(d0) orbits.
 *   - census:    Necklace census across periods [min_period..period], also
 *                reporting exact 2*Lambda > p necklace counts.
 *   - junction:  d_buf FIFO shift-buffer converter automaton from an
 *                OUTER_PROP carry stream, tracking back-edges to root so
 *                same-stream PROP->PROP converters (am == a_mask) are counted
 *                alongside diff-stream PROP->PROP, PROP->SYM, and Kahn DAG
 *                cycle status.
 *   - rotations: Exhausts all cyclic rotations of (ov_mask, a_mask) in
 *                junction mode to verify phase-0 independence directly.
 *   - center:    Midpoint closure verifier (d_buf = Lambda / 2) for both even
 *                (e = 0) and odd (e = 1) finite central blocks.
 *
 * Every CLI option provides both a single-letter short alias and a long form.
 */

#include <getopt.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_PERIOD 25
#define MAX_FIFO 4

typedef enum {
    FAULT_NONE = 0,
    FAULT_DROP_CARRY_SHIFT = 1,
    FAULT_IGNORE_SYM = 2,
    FAULT_SKIP_ROOT_RETURN = 3,
    FAULT_WRONG_FIFO_END = 4
} fault_mode_t;

/* -------------------- OUTER TRANSDUCER TABLE -------------------- */

typedef struct {
    uint32_t a_bits;
    uint32_t c_bits;
    uint8_t p_vals[MAX_PERIOD];
} OuterNode;

static int outer_node_eq(const OuterNode *lhs, const OuterNode *rhs, int p) {
    if (lhs->a_bits != rhs->a_bits || lhs->c_bits != rhs->c_bits) {
        return 0;
    }
    return memcmp(lhs->p_vals, rhs->p_vals, (size_t)p) == 0;
}

static uint64_t outer_node_hash(const OuterNode *nd, int p) {
    uint64_t h = 0xcbf29ce484222325ULL;
    h ^= (uint64_t)nd->a_bits;
    h *= 0x100000001b3ULL;
    h ^= (uint64_t)nd->c_bits;
    h *= 0x100000001b3ULL;
    for (int t = 0; t < p; t++) {
        h ^= (uint64_t)nd->p_vals[t];
        h *= 0x100000001b3ULL;
    }
    return h;
}

typedef struct {
    OuterNode *nodes;
    int *depths;
    int32_t *buckets;
    size_t cap;
    size_t nbuckets;
    size_t count;
} OuterGraph;

static int outer_graph_init(OuterGraph *G, size_t max_nodes) {
    G->cap = max_nodes;
    G->nbuckets = 1024;
    while (G->nbuckets < max_nodes * 2) {
        G->nbuckets <<= 1;
    }
    G->nodes = (OuterNode *)calloc(G->cap, sizeof(OuterNode));
    G->depths = (int *)calloc(G->cap, sizeof(int));
    G->buckets = (int32_t *)malloc(G->nbuckets * sizeof(int32_t));
    if (!G->nodes || !G->depths || !G->buckets) {
        free(G->nodes);
        free(G->depths);
        free(G->buckets);
        return -1;
    }
    memset(G->buckets, -1, G->nbuckets * sizeof(int32_t));
    G->count = 0;
    return 0;
}

static void outer_graph_reset(OuterGraph *G) {
    memset(G->buckets, -1, G->nbuckets * sizeof(int32_t));
    G->count = 0;
}

static void outer_graph_free(OuterGraph *G) {
    free(G->nodes);
    free(G->depths);
    free(G->buckets);
}

/* Returns >=0 if newly added, -1 if duplicate, -2 if capacity reached. */
static int outer_graph_push(OuterGraph *G, const OuterNode *nd, int depth,
                            int p) {
    uint64_t h = outer_node_hash(nd, p);
    size_t mask = G->nbuckets - 1;
    size_t slot = (size_t)(h & mask);
    while (G->buckets[slot] != -1) {
        int32_t id = G->buckets[slot];
        if (outer_node_eq(&G->nodes[id], nd, p)) {
            return -1;
        }
        slot = (slot + 1) & mask;
    }
    if (G->count >= G->cap) {
        return -2;
    }
    int32_t id = (int32_t)G->count++;
    G->nodes[id] = *nd;
    G->depths[id] = depth;
    G->buckets[slot] = id;
    return id;
}

typedef struct {
    int base;
    int p;
    uint32_t ov_mask;
    int at_col0;
    fault_mode_t fault;
    const OuterNode *src;
    OuterGraph *G;
    int next_depth;
    int capped;
    int s0_sum;
    uint32_t next_a;
    uint32_t next_c;
    uint8_t next_p[MAX_PERIOD];
} OuterExpand;

static void outer_expand_dfs(OuterExpand *ex, int t, int hi_cur, int lo_cur) {
    if (ex->capped) {
        return;
    }
    int b = ex->base;
    int p = ex->p;
    if (t == p) {
        if (hi_cur + lo_cur != ex->s0_sum) {
            return;
        }
        if (ex->at_col0 && hi_cur == 0) {
            return;
        }
        OuterNode dst;
        memset(&dst, 0, sizeof(dst));
        dst.a_bits = ex->next_a;
        dst.c_bits = ex->next_c;
        memcpy(dst.p_vals, ex->next_p, (size_t)p);
        if (outer_graph_push(ex->G, &dst, ex->next_depth, p) == -2) {
            ex->capped = 1;
        }
        return;
    }
    if (ex->at_col0 && t > 0 && hi_cur == 0) {
        return;
    }

    int s_t = (t == 0) ? ex->s0_sum : (hi_cur + lo_cur);
    int a_t = (ex->src->a_bits >> t) & 1;
    int c_t = (ex->src->c_bits >> t) & 1;
    int lam_t = (ex->ov_mask >> t) & 1;

    int lo_sum = s_t + a_t;
    int lo_nxt = lo_sum % b;
    int a_nxt = lo_sum / b;
    if (a_nxt) {
        ex->next_a |= (1u << t);
    } else {
        ex->next_a &= ~(1u << t);
    }

    for (int c_nxt = 0; c_nxt <= 1; c_nxt++) {
        int hi_sum = s_t + c_nxt;
        if (hi_sum / b != c_t) {
            continue;
        }
        if (c_nxt) {
            ex->next_c |= (1u << t);
        } else {
            ex->next_c &= ~(1u << t);
        }
        int written_hi = hi_sum % b;
        int hi_nxt;
        if (lam_t && ex->fault != FAULT_DROP_CARRY_SHIFT) {
            hi_nxt = ex->src->p_vals[t];
            ex->next_p[t] = (uint8_t)written_hi;
        } else {
            hi_nxt = written_hi;
            ex->next_p[t] = 0;
        }
        outer_expand_dfs(ex, t + 1, hi_nxt, lo_nxt);
        if (ex->capped) {
            return;
        }
    }
}

typedef struct {
    size_t states;
    int max_depth;
    int capped;
    int prop_hits;
    uint32_t prop_amasks[64];
    int n_amasks;
    int sym_hits_total;
    int sym_by_d[32];
} OuterSummary;

static OuterSummary evaluate_outer(OuterGraph *G, int base, int p,
                                   uint32_t ov_mask, fault_mode_t fault) {
    OuterSummary sum;
    memset(&sum, 0, sizeof(sum));
    outer_graph_reset(G);

    OuterNode root;
    memset(&root, 0, sizeof(root));
    root.a_bits = 0;
    root.c_bits = ov_mask;
    for (int t = 0; t < p; t++) {
        root.p_vals[t] = (uint8_t)((ov_mask >> t) & 1);
    }
    outer_graph_push(G, &root, 0, p);

    size_t head = 0;
    int capped = 0;
    int max_depth = 0;
    while (head < G->count && !capped) {
        OuterNode cur = G->nodes[head];
        int d = G->depths[head];
        if (d > max_depth) {
            max_depth = d;
        }
        OuterExpand ex;
        memset(&ex, 0, sizeof(ex));
        ex.base = base;
        ex.p = p;
        ex.ov_mask = ov_mask;
        ex.at_col0 = (head == 0);
        ex.fault = fault;
        ex.src = &cur;
        ex.G = G;
        ex.next_depth = d + 1;

        int s_lo = ex.at_col0 ? 1 : 0;
        int s_hi = 2 * base - 2;
        for (int s0 = s_lo; s0 <= s_hi && !capped; s0++) {
            ex.s0_sum = s0;
            outer_expand_dfs(&ex, 0, 0, 0);
            if (ex.capped) {
                capped = 1;
            }
        }
        head++;
    }

    OuterNode sym_targets[32];
    int sym_ok[32];
    memset(sym_ok, 0, sizeof(sym_ok));
    if (fault != FAULT_IGNORE_SYM) {
        for (int d0 = 0; d0 < base && d0 < 32; d0++) {
            int cur_d = d0;
            int valid = 1;
            OuterNode st;
            memset(&st, 0, sizeof(st));
            for (int t = 0; t < p; t++) {
                if (2 * cur_d == base - 1) {
                    valid = 0;
                    break;
                }
                int h_t = (2 * cur_d >= base) ? 1 : 0;
                int nxt_d = (2 * cur_d + h_t) % base;
                if (h_t) {
                    st.a_bits |= (1u << t);
                    st.c_bits |= (1u << t);
                }
                if ((ov_mask >> t) & 1) {
                    st.p_vals[t] = (uint8_t)nxt_d;
                }
                cur_d = nxt_d;
            }
            if (valid && cur_d == d0) {
                sym_ok[d0] = 1;
                sym_targets[d0] = st;
            }
        }
    }

    uint32_t full = (1u << p) - 1u;
    for (size_t i = 1; i < G->count; i++) {
        const OuterNode *nd = &G->nodes[i];
        if ((nd->a_bits ^ nd->c_bits) == full) {
            int ok = 1;
            for (int t = 0; t < p; t++) {
                int exp_p = ((ov_mask >> t) & 1)
                    ? ((base - 1) * ((nd->a_bits >> t) & 1))
                    : 0;
                if (nd->p_vals[t] != exp_p) {
                    ok = 0;
                    break;
                }
            }
            if (ok) {
                sum.prop_hits++;
                int dup = 0;
                for (int k = 0; k < sum.n_amasks; k++) {
                    if (sum.prop_amasks[k] == nd->a_bits) {
                        dup = 1;
                        break;
                    }
                }
                if (!dup && sum.n_amasks < 64) {
                    sum.prop_amasks[sum.n_amasks++] = nd->a_bits;
                }
            }
        }
        for (int d0 = 0; d0 < base && d0 < 32; d0++) {
            if (sym_ok[d0] && outer_node_eq(nd, &sym_targets[d0], p)) {
                sum.sym_by_d[d0]++;
                sum.sym_hits_total++;
            }
        }
    }

    sum.states = G->count;
    sum.max_depth = max_depth;
    sum.capped = capped;
    return sum;
}

static int is_min_rotation(uint32_t mask, int p) {
    uint32_t full = (1u << p) - 1u;
    for (int s = 1; s < p; s++) {
        uint32_t r = ((mask >> s) | (mask << (p - s))) & full;
        if (r < mask) {
            return 0;
        }
    }
    return 1;
}

/* -------------------- JUNCTION & CENTER GRAPH -------------------- */

typedef struct {
    uint32_t a_bits;
    uint32_t c_bits;
    uint8_t p_vals[MAX_PERIOD];
    uint8_t fifo_hi[MAX_FIFO];
    uint8_t fifo_lo[MAX_FIFO];
} JuncNode;

static int junc_node_eq(const JuncNode *x, const JuncNode *y, int p, int db) {
    if (x->a_bits != y->a_bits || x->c_bits != y->c_bits) {
        return 0;
    }
    if (memcmp(x->p_vals, y->p_vals, (size_t)p) != 0) {
        return 0;
    }
    if (memcmp(x->fifo_hi, y->fifo_hi, (size_t)db) != 0) {
        return 0;
    }
    return memcmp(x->fifo_lo, y->fifo_lo, (size_t)db) == 0;
}

static uint64_t junc_node_hash(const JuncNode *x, int p, int db) {
    uint64_t h = 0xcbf29ce484222325ULL;
    h ^= x->a_bits;
    h *= 0x100000001b3ULL;
    h ^= x->c_bits;
    h *= 0x100000001b3ULL;
    for (int t = 0; t < p; t++) {
        h ^= x->p_vals[t];
        h *= 0x100000001b3ULL;
    }
    for (int j = 0; j < db; j++) {
        h ^= ((uint64_t)x->fifo_hi[j] << 8) | x->fifo_lo[j];
        h *= 0x100000001b3ULL;
    }
    return h;
}

typedef struct {
    JuncNode *nodes;
    int *depths;
    int32_t *buckets;
    int32_t *head_edge;
    int32_t *edge_to;
    int32_t *edge_nxt;
    int32_t *indeg;
    size_t cap;
    size_t nbuckets;
    size_t count;
    size_t edge_cap;
    size_t edge_count;
} JuncGraph;

static int junc_graph_init(JuncGraph *G, size_t max_nodes, int track_edges) {
    G->cap = max_nodes;
    G->nbuckets = 1024;
    while (G->nbuckets < max_nodes * 2) {
        G->nbuckets <<= 1;
    }
    G->nodes = (JuncNode *)calloc(G->cap, sizeof(JuncNode));
    G->depths = (int *)calloc(G->cap, sizeof(int));
    G->buckets = (int32_t *)malloc(G->nbuckets * sizeof(int32_t));
    if (!G->nodes || !G->depths || !G->buckets) {
        return -1;
    }
    memset(G->buckets, -1, G->nbuckets * sizeof(int32_t));
    G->count = 0;
    G->edge_count = 0;
    if (track_edges) {
        G->head_edge = (int32_t *)malloc(G->cap * sizeof(int32_t));
        G->indeg = (int32_t *)calloc(G->cap, sizeof(int32_t));
        G->edge_cap = max_nodes * 4;
        if (G->edge_cap < 4096) {
            G->edge_cap = 4096;
        }
        G->edge_to = (int32_t *)malloc(G->edge_cap * sizeof(int32_t));
        G->edge_nxt = (int32_t *)malloc(G->edge_cap * sizeof(int32_t));
        if (!G->head_edge || !G->indeg || !G->edge_to || !G->edge_nxt) {
            return -1;
        }
        memset(G->head_edge, -1, G->cap * sizeof(int32_t));
    } else {
        G->head_edge = NULL;
        G->indeg = NULL;
        G->edge_to = NULL;
        G->edge_nxt = NULL;
        G->edge_cap = 0;
    }
    return 0;
}

static void junc_graph_free(JuncGraph *G) {
    free(G->nodes);
    free(G->depths);
    free(G->buckets);
    free(G->head_edge);
    free(G->indeg);
    free(G->edge_to);
    free(G->edge_nxt);
}

static int junc_graph_intern(JuncGraph *G, const JuncNode *nd, int depth,
                             int p, int db) {
    uint64_t h = junc_node_hash(nd, p, db);
    size_t mask = G->nbuckets - 1;
    size_t slot = (size_t)(h & mask);
    while (G->buckets[slot] != -1) {
        int32_t id = G->buckets[slot];
        if (junc_node_eq(&G->nodes[id], nd, p, db)) {
            return id;
        }
        slot = (slot + 1) & mask;
    }
    if (G->count >= G->cap) {
        return -2;
    }
    int32_t id = (int32_t)G->count++;
    G->nodes[id] = *nd;
    G->depths[id] = depth;
    G->buckets[slot] = id;
    return id;
}

static int junc_graph_add_edge(JuncGraph *G, int32_t u, int32_t v) {
    if (!G->head_edge) {
        return 0;
    }
    for (int32_t e = G->head_edge[u]; e != -1; e = G->edge_nxt[e]) {
        if (G->edge_to[e] == v) {
            return 0;
        }
    }
    if (G->edge_count >= G->edge_cap) {
        size_t ncap = G->edge_cap * 2;
        int32_t *nto = (int32_t *)realloc(G->edge_to, ncap * sizeof(int32_t));
        int32_t *nnx = (int32_t *)realloc(G->edge_nxt, ncap * sizeof(int32_t));
        if (!nto || !nnx) {
            return -1;
        }
        G->edge_to = nto;
        G->edge_nxt = nnx;
        G->edge_cap = ncap;
    }
    int32_t e = (int32_t)G->edge_count++;
    G->edge_to[e] = v;
    G->edge_nxt[e] = G->head_edge[u];
    G->head_edge[u] = e;
    G->indeg[v]++;
    return 0;
}

typedef struct {
    int base;
    int p;
    int dbuf;
    uint32_t ov_mask;
    fault_mode_t fault;
    int32_t src_id;
    const JuncNode *src;
    JuncGraph *G;
    int next_depth;
    int capped;
    int in_hi;
    int in_lo;
    uint32_t next_a;
    uint32_t next_c;
    uint8_t next_p[MAX_PERIOD];
} JuncExpand;

static void junc_expand_dfs(JuncExpand *ex, int t, int hi_cur, int lo_cur) {
    if (ex->capped) {
        return;
    }
    int b = ex->base;
    int p = ex->p;
    int db = ex->dbuf;
    if (t == p) {
        int req_hi = (ex->fault == FAULT_WRONG_FIFO_END)
            ? ex->in_hi
            : ex->src->fifo_hi[0];
        int req_lo = (ex->fault == FAULT_WRONG_FIFO_END)
            ? ex->in_lo
            : ex->src->fifo_lo[0];
        if (hi_cur != req_hi || lo_cur != req_lo) {
            return;
        }
        JuncNode dst;
        memset(&dst, 0, sizeof(dst));
        dst.a_bits = ex->next_a;
        dst.c_bits = ex->next_c;
        memcpy(dst.p_vals, ex->next_p, (size_t)p);
        for (int j = 0; j < db - 1; j++) {
            dst.fifo_hi[j] = ex->src->fifo_hi[j + 1];
            dst.fifo_lo[j] = ex->src->fifo_lo[j + 1];
        }
        dst.fifo_hi[db - 1] = (uint8_t)ex->in_hi;
        dst.fifo_lo[db - 1] = (uint8_t)ex->in_lo;

        int id = junc_graph_intern(ex->G, &dst, ex->next_depth, p, db);
        if (id == -2) {
            ex->capped = 1;
            return;
        }
        if (junc_graph_add_edge(ex->G, ex->src_id, id) != 0) {
            ex->capped = 1;
        }
        return;
    }

    int s_t = hi_cur + lo_cur;
    int a_t = (ex->src->a_bits >> t) & 1;
    int c_t = (ex->src->c_bits >> t) & 1;
    int lam_t = (ex->ov_mask >> t) & 1;

    int lo_sum = s_t + a_t;
    int lo_nxt = lo_sum % b;
    int a_nxt = lo_sum / b;
    if (a_nxt) {
        ex->next_a |= (1u << t);
    } else {
        ex->next_a &= ~(1u << t);
    }

    for (int c_nxt = 0; c_nxt <= 1; c_nxt++) {
        int hi_sum = s_t + c_nxt;
        if (hi_sum / b != c_t) {
            continue;
        }
        if (c_nxt) {
            ex->next_c |= (1u << t);
        } else {
            ex->next_c &= ~(1u << t);
        }
        int written_hi = hi_sum % b;
        int hi_nxt;
        if (lam_t && ex->fault != FAULT_DROP_CARRY_SHIFT) {
            hi_nxt = ex->src->p_vals[t];
            ex->next_p[t] = (uint8_t)written_hi;
        } else {
            hi_nxt = written_hi;
            ex->next_p[t] = 0;
        }
        junc_expand_dfs(ex, t + 1, hi_nxt, lo_nxt);
        if (ex->capped) {
            return;
        }
    }
}

typedef struct {
    size_t states;
    size_t edges;
    int max_depth;
    int capped;
    int has_cycle;
    int root_indeg;
    int prop_same_hits;
    int prop_diff_hits;
    int sym_hits;
} JuncSummary;

static int run_junction_eval(int base, int p, uint32_t ov_mask,
                             uint32_t a_mask, int dbuf, size_t max_states,
                             fault_mode_t fault, JuncSummary *out) {
    JuncGraph G;
    if (junc_graph_init(&G, max_states, 1) != 0) {
        return -1;
    }
    uint32_t full = (1u << p) - 1u;
    int a_last = (a_mask >> (p - 1)) & 1;
    int u0 = (base - 1) * a_last;
    int v0 = (base - 1) * (1 - a_last);

    JuncNode root;
    memset(&root, 0, sizeof(root));
    root.a_bits = a_mask;
    root.c_bits = full ^ a_mask;
    for (int t = 0; t < p; t++) {
        root.p_vals[t] = (uint8_t)(
            ((ov_mask >> t) & 1) ? ((base - 1) * ((a_mask >> t) & 1)) : 0
        );
    }
    for (int j = 0; j < dbuf; j++) {
        root.fifo_hi[j] = (uint8_t)u0;
        root.fifo_lo[j] = (uint8_t)v0;
    }
    junc_graph_intern(&G, &root, 0, p, dbuf);

    size_t head = 0;
    int capped = 0;
    int max_depth = 0;
    while (head < G.count && !capped) {
        JuncNode cur = G.nodes[head];
        int d = G.depths[head];
        if (d > max_depth) {
            max_depth = d;
        }
        JuncExpand ex;
        memset(&ex, 0, sizeof(ex));
        ex.base = base;
        ex.p = p;
        ex.dbuf = dbuf;
        ex.ov_mask = ov_mask;
        ex.fault = fault;
        ex.src_id = (int32_t)head;
        ex.src = &cur;
        ex.G = &G;
        ex.next_depth = d + 1;

        for (int hi = 0; hi < base && !capped; hi++) {
            for (int lo = 0; lo < base && !capped; lo++) {
                if (head == 0 && hi == u0 && lo == v0) {
                    continue;
                }
                ex.in_hi = hi;
                ex.in_lo = lo;
                junc_expand_dfs(&ex, 0, hi, lo);
                if (ex.capped) {
                    capped = 1;
                }
            }
        }
        head++;
    }

    int has_cycle = -1;
    if (!capped) {
        int32_t *ind = (int32_t *)malloc(G.count * sizeof(int32_t));
        int32_t *q = (int32_t *)malloc(G.count * sizeof(int32_t));
        if (!ind || !q) {
            free(ind);
            free(q);
            junc_graph_free(&G);
            return -1;
        }
        memcpy(ind, G.indeg, G.count * sizeof(int32_t));
        size_t qh = 0;
        size_t qt = 0;
        for (size_t i = 0; i < G.count; i++) {
            if (ind[i] == 0) {
                q[qt++] = (int32_t)i;
            }
        }
        while (qh < qt) {
            int32_t u = q[qh++];
            for (int32_t e = G.head_edge[u]; e != -1; e = G.edge_nxt[e]) {
                int32_t v = G.edge_to[e];
                if (--ind[v] == 0) {
                    q[qt++] = v;
                }
            }
        }
        has_cycle = (qt < G.count) ? 1 : 0;
        free(ind);
        free(q);
    }

    JuncNode sym_targets[32];
    int sym_ok[32];
    memset(sym_ok, 0, sizeof(sym_ok));
    if (fault != FAULT_IGNORE_SYM) {
        for (int d0 = 0; d0 < base && d0 < 32; d0++) {
            int cur_d = d0;
            int valid = 1;
            JuncNode st;
            memset(&st, 0, sizeof(st));
            for (int t = 0; t < p; t++) {
                if (2 * cur_d == base - 1) {
                    valid = 0;
                    break;
                }
                int h_t = (2 * cur_d >= base) ? 1 : 0;
                int nxt_d = (2 * cur_d + h_t) % base;
                if (h_t) {
                    st.a_bits |= (1u << t);
                    st.c_bits |= (1u << t);
                }
                if ((ov_mask >> t) & 1) {
                    st.p_vals[t] = (uint8_t)nxt_d;
                }
                cur_d = nxt_d;
            }
            if (valid && cur_d == d0) {
                for (int j = 0; j < dbuf; j++) {
                    st.fifo_hi[j] = (uint8_t)d0;
                    st.fifo_lo[j] = (uint8_t)d0;
                }
                sym_ok[d0] = 1;
                sym_targets[d0] = st;
            }
        }
    }

    int prop_same = 0;
    int prop_diff = 0;
    int sym_hits = 0;
    for (size_t i = 0; i < G.count; i++) {
        if (i == 0) {
            if (fault == FAULT_SKIP_ROOT_RETURN || G.indeg[0] == 0) {
                continue;
            }
        }
        const JuncNode *nd = &G.nodes[i];
        if ((nd->a_bits ^ nd->c_bits) == full) {
            int al = (nd->a_bits >> (p - 1)) & 1;
            int ui = (base - 1) * al;
            int vi = (base - 1) * (1 - al);
            int ok = 1;
            for (int t = 0; t < p; t++) {
                int exp_p = ((ov_mask >> t) & 1)
                    ? ((base - 1) * ((nd->a_bits >> t) & 1))
                    : 0;
                if (nd->p_vals[t] != exp_p) {
                    ok = 0;
                    break;
                }
            }
            for (int j = 0; j < dbuf && ok; j++) {
                if (nd->fifo_hi[j] != ui || nd->fifo_lo[j] != vi) {
                    ok = 0;
                }
            }
            if (ok) {
                if (nd->a_bits == a_mask) {
                    prop_same++;
                } else {
                    prop_diff++;
                }
            }
        }
        for (int d0 = 0; d0 < base && d0 < 32; d0++) {
            if (sym_ok[d0] && junc_node_eq(nd, &sym_targets[d0], p, dbuf)) {
                sym_hits++;
            }
        }
    }

    memset(out, 0, sizeof(*out));
    out->states = G.count;
    out->edges = G.edge_count;
    out->max_depth = max_depth;
    out->capped = capped;
    out->has_cycle = has_cycle;
    out->root_indeg = G.indeg[0];
    out->prop_same_hits = prop_same;
    out->prop_diff_hits = prop_diff;
    out->sym_hits = sym_hits;
    junc_graph_free(&G);
    return 0;
}

static int eval_center_slice(int base, int p, int dbuf, uint32_t ov_mask,
                             const JuncNode *nd, int odd_center) {
    int hits = 0;
    int z_choices = odd_center ? base : 1;
    uint8_t cur_slice[64];
    uint8_t nxt_slice[64];
    uint8_t sum_slice[64];

    for (int z0 = 0; z0 < z_choices; z0++) {
        int rho = odd_center;
        if (odd_center) {
            cur_slice[0] = (uint8_t)z0;
        }
        int ok = 1;
        for (int t = 0; t < p; t++) {
            int a_t = (nd->a_bits >> t) & 1;
            int c_t = (nd->c_bits >> t) & 1;
            int lam_t = (ov_mask >> t) & 1;

            int carry = a_t;
            for (int i = 0; i < rho; i++) {
                int col = cur_slice[rho - 1 - i] + cur_slice[i] + carry;
                sum_slice[rho - 1 - i] = (uint8_t)(col % base);
                carry = col / base;
            }
            if (carry != c_t) {
                ok = 0;
                break;
            }
            if (lam_t) {
                nxt_slice[0] = nd->p_vals[t];
                memcpy(nxt_slice + 1, sum_slice, (size_t)rho);
                rho++;
            } else {
                memcpy(nxt_slice, sum_slice, (size_t)rho);
            }
            memcpy(cur_slice, nxt_slice, (size_t)rho);
        }
        if (!ok || rho != 2 * dbuf + odd_center) {
            continue;
        }
        for (int j = 0; j < dbuf; j++) {
            if (cur_slice[j] != nd->fifo_hi[j] ||
                cur_slice[rho - 1 - j] != nd->fifo_lo[j]) {
                ok = 0;
                break;
            }
        }
        if (odd_center && cur_slice[dbuf] != z0) {
            ok = 0;
        }
        if (ok) {
            hits++;
        }
    }
    return hits;
}

static int run_center_eval(int base, int p, uint32_t ov_mask, uint32_t a_mask,
                           size_t max_states, fault_mode_t fault) {
    int lam = __builtin_popcount(ov_mask);
    int dbuf = lam / 2;
    JuncGraph G;
    if (junc_graph_init(&G, max_states, 0) != 0) {
        return 1;
    }
    uint32_t full = (1u << p) - 1u;
    int a_last = (a_mask >> (p - 1)) & 1;
    int u0 = (base - 1) * a_last;
    int v0 = (base - 1) * (1 - a_last);

    JuncNode root;
    memset(&root, 0, sizeof(root));
    root.a_bits = a_mask;
    root.c_bits = full ^ a_mask;
    for (int t = 0; t < p; t++) {
        root.p_vals[t] = (uint8_t)(
            ((ov_mask >> t) & 1) ? ((base - 1) * ((a_mask >> t) & 1)) : 0
        );
    }
    for (int j = 0; j < dbuf; j++) {
        root.fifo_hi[j] = (uint8_t)u0;
        root.fifo_lo[j] = (uint8_t)v0;
    }
    junc_graph_intern(&G, &root, 0, p, dbuf);

    size_t head = 0;
    int capped = 0;
    int max_depth = 0;
    int hits_e0 = 0;
    int hits_e1 = 0;
    while (head < G.count && !capped) {
        JuncNode cur = G.nodes[head];
        int d = G.depths[head];
        if (d > max_depth) {
            max_depth = d;
        }
        hits_e0 += eval_center_slice(base, p, dbuf, ov_mask, &cur, 0);
        hits_e1 += eval_center_slice(base, p, dbuf, ov_mask, &cur, 1);

        JuncExpand ex;
        memset(&ex, 0, sizeof(ex));
        ex.base = base;
        ex.p = p;
        ex.dbuf = dbuf;
        ex.ov_mask = ov_mask;
        ex.fault = fault;
        ex.src_id = (int32_t)head;
        ex.src = &cur;
        ex.G = &G;
        ex.next_depth = d + 1;

        for (int hi = 0; hi < base && !capped; hi++) {
            for (int lo = 0; lo < base && !capped; lo++) {
                if (head == 0 && hi == u0 && lo == v0) {
                    continue;
                }
                ex.in_hi = hi;
                ex.in_lo = lo;
                junc_expand_dfs(&ex, 0, hi, lo);
                if (ex.capped) {
                    capped = 1;
                }
            }
        }
        head++;
    }

    printf("{\"mode\":\"center\",\"base\":%d,\"period\":%d,\"ov_mask\":%u,"
           "\"a_mask\":%u,\"d_buf\":%d,\"states\":%zu,\"max_depth\":%d,"
           "\"capped\":%d,\"hits_e0\":%d,\"hits_e1\":%d}\n",
           base, p, ov_mask, a_mask, dbuf, G.count, max_depth, capped,
           hits_e0, hits_e1);
    junc_graph_free(&G);
    return 0;
}

static uint32_t rotate_bits(uint32_t mask, int p, int shift) {
    uint32_t full = (1u << p) - 1u;
    shift %= p;
    if (shift == 0) {
        return mask & full;
    }
    return ((mask >> shift) | (mask << (p - shift))) & full;
}

static void print_usage(const char *prog) {
    printf("Usage: %s [OPTIONS]\n\n"
           "Second carry-transducer program (separate from carry_transducer.c).\n\n"
           "Options (every option has a single-letter short alias):\n"
           "  -M, --mode MODE          Mode: outer, census, junction,\n"
           "                           rotations, center\n"
           "  -b, --base BASE          Number base 2..32 (default: 10)\n"
           "  -p, --period PERIOD      Period p or max period in census\n"
           "  -q, --min-period MINP    Minimum period in census (default: 1)\n"
           "  -w, --ov-mask MASK       Overflow bitmask\n"
           "  -a, --a-mask MASK        Outer PROP carry bitmask\n"
           "  -d, --d-buf DBUF         FIFO shift-buffer size (default: 1)\n"
           "  -s, --max-states MAXS    Max BFS states (default: 16000000)\n"
           "  -f, --full-ov FLAG       1 = include 2*Lambda > p in census\n"
           "  -x, --corrupt FAULT      Planted fault: none, drop-shift,\n"
           "                           ignore-sym, skip-root-return,\n"
           "                           wrong-fifo\n"
           "  -h, --help               Show this help message and exit\n",
           prog);
}

int main(int argc, char **argv) {
    const char *mode = "outer";
    int base = 10;
    int period = 4;
    int min_period = 1;
    uint32_t ov_mask = 0xAu;
    uint32_t a_mask = 0xAu;
    int dbuf = 1;
    size_t max_states = 16000000;
    int full_ov = 1;
    fault_mode_t fault = FAULT_NONE;

    static struct option long_options[] = {
        {"mode", required_argument, NULL, 'M'},
        {"base", required_argument, NULL, 'b'},
        {"period", required_argument, NULL, 'p'},
        {"min-period", required_argument, NULL, 'q'},
        {"ov-mask", required_argument, NULL, 'w'},
        {"a-mask", required_argument, NULL, 'a'},
        {"d-buf", required_argument, NULL, 'd'},
        {"max-states", required_argument, NULL, 's'},
        {"full-ov", required_argument, NULL, 'f'},
        {"corrupt", required_argument, NULL, 'x'},
        {"help", no_argument, NULL, 'h'},
        {NULL, 0, NULL, 0}
    };

    int opt;
    const char *short_opts = "M:b:p:q:w:a:d:s:f:x:h";
    while ((opt = getopt_long(argc, argv, short_opts, long_options,
                              NULL)) != -1) {
        switch (opt) {
        case 'M':
            mode = optarg;
            break;
        case 'b':
            base = atoi(optarg);
            break;
        case 'p':
            period = atoi(optarg);
            break;
        case 'q':
            min_period = atoi(optarg);
            break;
        case 'w':
            ov_mask = (uint32_t)strtoul(optarg, NULL, 0);
            break;
        case 'a':
            a_mask = (uint32_t)strtoul(optarg, NULL, 0);
            break;
        case 'd':
            dbuf = atoi(optarg);
            break;
        case 's':
            max_states = (size_t)strtoull(optarg, NULL, 0);
            break;
        case 'f':
            full_ov = atoi(optarg);
            break;
        case 'x':
            if (strcmp(optarg, "none") == 0) {
                fault = FAULT_NONE;
            } else if (strcmp(optarg, "drop-shift") == 0) {
                fault = FAULT_DROP_CARRY_SHIFT;
            } else if (strcmp(optarg, "ignore-sym") == 0) {
                fault = FAULT_IGNORE_SYM;
            } else if (strcmp(optarg, "skip-root-return") == 0) {
                fault = FAULT_SKIP_ROOT_RETURN;
            } else if (strcmp(optarg, "wrong-fifo") == 0) {
                fault = FAULT_WRONG_FIFO_END;
            } else {
                fprintf(stderr, "Unknown fault mode: %s\n", optarg);
                return 2;
            }
            break;
        case 'h':
            print_usage(argv[0]);
            return 0;
        default:
            return 2;
        }
    }

    if (base < 2 || base > 32 || period < 1 || period > MAX_PERIOD ||
        dbuf < 0 || dbuf > MAX_FIFO) {
        fprintf(stderr, "Parameter out of valid bounds\n");
        return 2;
    }

    if (strcmp(mode, "junction") == 0) {
        JuncSummary js;
        if (run_junction_eval(base, period, ov_mask, a_mask, dbuf, max_states,
                              fault, &js) != 0) {
            return 1;
        }
        printf("{\"mode\":\"junction\",\"base\":%d,\"period\":%d,"
               "\"ov_mask\":%u,\"a_mask\":%u,\"d_buf\":%d,"
               "\"states\":%zu,\"edges\":%zu,\"max_depth\":%d,"
               "\"capped\":%d,\"has_cycle\":%d,\"root_indeg\":%d,"
               "\"prop_same_hits\":%d,\"prop_diff_hits\":%d,"
               "\"sym_hits\":%d}\n",
               base, period, ov_mask, a_mask, dbuf, js.states, js.edges,
               js.max_depth, js.capped, js.has_cycle, js.root_indeg,
               js.prop_same_hits, js.prop_diff_hits, js.sym_hits);
        return 0;
    }

    if (strcmp(mode, "rotations") == 0) {
        printf("{\"mode\":\"rotations\",\"base\":%d,\"period\":%d,"
               "\"d_buf\":%d,\"rows\":[", base, period, dbuf);
        for (int s = 0; s < period; s++) {
            uint32_t rov = rotate_bits(ov_mask, period, s);
            uint32_t ram = rotate_bits(a_mask, period, s);
            JuncSummary js;
            if (run_junction_eval(base, period, rov, ram, dbuf, max_states,
                                  fault, &js) != 0) {
                return 1;
            }
            printf("%s{\"shift\":%d,\"ov_mask\":%u,\"a_mask\":%u,"
                   "\"states\":%zu,\"edges\":%zu,\"max_depth\":%d,"
                   "\"capped\":%d,\"has_cycle\":%d,\"root_indeg\":%d,"
                   "\"prop_same_hits\":%d,\"prop_diff_hits\":%d,"
                   "\"sym_hits\":%d}",
                   (s ? "," : ""), s, rov, ram, js.states, js.edges,
                   js.max_depth, js.capped, js.has_cycle, js.root_indeg,
                   js.prop_same_hits, js.prop_diff_hits, js.sym_hits);
        }
        printf("]}\n");
        return 0;
    }

    if (strcmp(mode, "center") == 0) {
        return run_center_eval(base, period, ov_mask, a_mask, max_states,
                               fault);
    }

    OuterGraph G;
    if (outer_graph_init(&G, max_states) != 0) {
        return 1;
    }

    if (strcmp(mode, "outer") == 0) {
        OuterSummary s = evaluate_outer(&G, base, period, ov_mask, fault);
        printf("{\"mode\":\"outer\",\"base\":%d,\"period\":%d,"
               "\"ov_mask\":%u,\"states\":%zu,\"max_depth\":%d,"
               "\"capped\":%d,\"prop_hits\":%d,\"sym_hits_total\":%d,"
               "\"prop_amasks\":[",
               base, period, ov_mask, s.states, s.max_depth, s.capped,
               s.prop_hits, s.sym_hits_total);
        for (int i = 0; i < s.n_amasks; i++) {
            printf("%s%u", (i ? "," : ""), s.prop_amasks[i]);
        }
        printf("],\"sym_by_d\":[");
        for (int d0 = 0; d0 < base && d0 < 32; d0++) {
            printf("%s%d", (d0 ? "," : ""), s.sym_by_d[d0]);
        }
        printf("]}\n");
        outer_graph_free(&G);
        return 0;
    }

    if (strcmp(mode, "census") == 0) {
        printf("{\"mode\":\"census\",\"base\":%d,\"min_period\":%d,"
               "\"max_period\":%d,\"full_ov\":%d,\"rows\":[",
               base, min_period, period, full_ov);
        for (int p = min_period; p <= period; p++) {
            uint32_t lim = 1u << p;
            int necklaces = 0;
            int over_half_necklaces = 0;
            int over_half_all_len1 = 1;
            size_t max_st = 0;
            int capped_cnt = 0;
            int prop_tot = 0;
            int sym_tot = 0;
            uint32_t hit_ov = 0;
            uint32_t capped_ov = 0;

            for (uint32_t m = 1; m < lim; m++) {
                if (!is_min_rotation(m, p)) {
                    continue;
                }
                int lam = __builtin_popcount(m);
                if (!full_ov && 2 * lam > p) {
                    continue;
                }
                necklaces++;
                OuterSummary s = evaluate_outer(&G, base, p, m, fault);
                if (2 * lam > p) {
                    over_half_necklaces++;
                    if (s.states != 1) {
                        over_half_all_len1 = 0;
                    }
                }
                if (s.states > max_st) {
                    max_st = s.states;
                }
                if (s.capped) {
                    capped_cnt++;
                    capped_ov = m;
                }
                if (s.prop_hits > 0) {
                    prop_tot += s.prop_hits;
                    hit_ov = m;
                }
                sym_tot += s.sym_hits_total;
            }
            printf("%s{\"period\":%d,\"necklaces\":%d,"
                   "\"over_half_necklaces\":%d,"
                   "\"over_half_all_die_depth0\":%d,"
                   "\"max_states\":%zu,\"capped\":%d,\"capped_ov_mask\":%u,"
                   "\"prop_hits\":%d,\"sym_hits\":%d,\"hit_ov_mask\":%u}",
                   (p > min_period ? "," : ""), p, necklaces,
                   over_half_necklaces, over_half_all_len1, max_st, capped_cnt,
                   capped_ov, prop_tot, sym_tot, hit_ov);
        }
        printf("]}\n");
        outer_graph_free(&G);
        return 0;
    }

    outer_graph_free(&G);
    fprintf(stderr, "Unknown mode: %s\n", mode);
    return 2;
}
