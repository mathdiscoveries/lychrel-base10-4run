/* Exact outside-in carry-transducer automaton engine for Base-10 Lychrel
 * multi-run template no-go verification (lychrel-base10-4run).
 *
 * Implements three exact finite-state reachability machines over arbitrary
 * boundary/junction/center block widths:
 *   1. outer / census: simultaneous reachability of OUTER_PROP and all
 *      periodic symmetric ABSORB/GEN orbits (OUTER_SYM(d0), f_b^P(d0) = d0).
 *   2. junction: shift-buffered converter automaton (d_buf >= 1) from an
 *      OUTER_PROP carry stream to inner PROP or inner SYM(d0) targets, plus
 *      exact Kahn topological cycle detection (strict DAG certification).
 *   3. center: midpoint closure automaton (d_buf = Lambda / 2) for both even
 *      (e = 0) and odd (e = 1) inner parities.
 *
 * Every CLI option provides both a single-letter short flag and a descriptive
 * long option (--help / -h lists all pairs). Emits structured JSON on stdout.
 */

#include <getopt.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_P 26
#define MAX_DBUF 4

typedef __uint128_t state_t;

typedef struct {
    state_t *keys;
    uint32_t *slot_idx;
    uint8_t *used;
    size_t cap;
    size_t mask;
} hashset_t;

static int hs_init(hashset_t *hs, size_t max_states, int with_slots) {
    size_t cap = 1024;
    while (cap < max_states * 2) {
        cap <<= 1;
    }
    hs->keys = (state_t *)malloc(cap * sizeof(state_t));
    hs->used = (uint8_t *)calloc(cap, sizeof(uint8_t));
    hs->slot_idx = with_slots
        ? (uint32_t *)malloc(cap * sizeof(uint32_t))
        : NULL;
    if (!hs->keys || !hs->used || (with_slots && !hs->slot_idx)) {
        free(hs->keys);
        free(hs->used);
        free(hs->slot_idx);
        return -1;
    }
    hs->cap = cap;
    hs->mask = cap - 1;
    return 0;
}

static void hs_free(hashset_t *hs) {
    free(hs->keys);
    free(hs->used);
    free(hs->slot_idx);
}

static void hs_clear(hashset_t *hs) {
    memset(hs->used, 0, hs->cap);
}

static inline uint64_t hash128(state_t x) {
    uint64_t lo = (uint64_t)x;
    uint64_t hi = (uint64_t)(x >> 64);
    uint64_t h = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    h ^= h >> 30;
    h *= 0xbf58476d1ce4e5b9ULL;
    h ^= h >> 27;
    h *= 0x94d049bb133111ebULL;
    h ^= h >> 31;
    return h;
}

/* Insert key; if with_slots, store q_pos and return 1 if new, 0 if existing
 * (writing existing index into *existing_pos if non-NULL).
 */
static inline int hs_insert(hashset_t *hs, state_t key, uint32_t q_pos,
                            uint32_t *existing_pos) {
    size_t idx = (size_t)hash128(key) & hs->mask;
    while (hs->used[idx]) {
        if (hs->keys[idx] == key) {
            if (existing_pos && hs->slot_idx) {
                *existing_pos = hs->slot_idx[idx];
            }
            return 0;
        }
        idx = (idx + 1) & hs->mask;
    }
    hs->used[idx] = 1;
    hs->keys[idx] = key;
    if (hs->slot_idx) {
        hs->slot_idx[idx] = q_pos;
    }
    if (existing_pos) {
        *existing_pos = q_pos;
    }
    return 1;
}

typedef enum {
    CORRUPT_NONE = 0,
    CORRUPT_SKIP_SYM = 1,
    CORRUPT_BAD_OV_SHIFT = 2,
    CORRUPT_BAD_DBUF = 3,
    CORRUPT_SKIP_ROOT_RETURN = 4
} corrupt_t;

typedef struct {
    int base;
    int P;
    int d_buf;
    int dbits;
    int ov[MAX_P];
    corrupt_t corrupt;
} actx_t;

static state_t pack_state(const actx_t *ctx, const int *a, const int *c,
                          const int *p, const int *b_hi, const int *b_lo) {
    state_t key = 0;
    for (int t = 0; t < ctx->P; t++) {
        key |= ((state_t)(a[t] & 1)) << (2 * t);
        key |= ((state_t)(c[t] & 1)) << (2 * t + 1);
    }
    int shift = 2 * ctx->P;
    for (int t = 0; t < ctx->P; t++) {
        if (ctx->ov[t]) {
            key |= ((state_t)p[t]) << shift;
            shift += ctx->dbits;
        }
    }
    for (int j = 0; j < ctx->d_buf; j++) {
        key |= ((state_t)b_hi[j]) << shift;
        shift += ctx->dbits;
        key |= ((state_t)b_lo[j]) << shift;
        shift += ctx->dbits;
    }
    return key;
}

static void unpack_state(const actx_t *ctx, state_t key, int *a, int *c,
                         int *p, int *b_hi, int *b_lo) {
    for (int t = 0; t < ctx->P; t++) {
        a[t] = (int)((key >> (2 * t)) & 1);
        c[t] = (int)((key >> (2 * t + 1)) & 1);
        p[t] = 0;
    }
    int shift = 2 * ctx->P;
    uint32_t dmask = (1U << ctx->dbits) - 1U;
    for (int t = 0; t < ctx->P; t++) {
        if (ctx->ov[t]) {
            p[t] = (int)((key >> shift) & dmask);
            shift += ctx->dbits;
        }
    }
    for (int j = 0; j < ctx->d_buf; j++) {
        b_hi[j] = (int)((key >> shift) & dmask);
        shift += ctx->dbits;
        b_lo[j] = (int)((key >> shift) & dmask);
        shift += ctx->dbits;
    }
}

static int is_canonical_necklace(uint32_t mask, int P) {
    uint32_t full = (P == 32) ? 0xFFFFFFFFU : ((1U << P) - 1U);
    for (int shift = 1; shift < P; shift++) {
        uint32_t rot = ((mask >> shift) | (mask << (P - shift))) & full;
        if (rot < mask) {
            return 0;
        }
    }
    return 1;
}

typedef struct {
    uint32_t *edges_u;
    uint32_t *edges_v;
    size_t n_edges;
    size_t cap_edges;
} edge_buf_t;

typedef struct {
    const actx_t *ctx;
    const int *a;
    const int *c;
    const int *p;
    const int *b_hi;
    const int *b_lo;
    int hi0;
    int lo0;
    uint32_t cur_idx;
    int na[MAX_P];
    int nc[MAX_P];
    int np[MAX_P];
    state_t *queue;
    uint32_t *parent;
    uint16_t *col_used;
    size_t *q_tail;
    size_t max_states;
    hashset_t *hs;
    edge_buf_t *eb;
    int *root_returns;
    int *hit_cap;
} step_dfs_t;

static void dfs_phase(step_dfs_t *st, int t, int hi, int lo) {
    if (*st->hit_cap) {
        return;
    }
    const actx_t *ctx = st->ctx;
    if (t == ctx->P) {
        int match = 0;
        if (ctx->d_buf == 0) {
            match = (hi == st->hi0 && lo == st->lo0);
        } else if (ctx->corrupt == CORRUPT_BAD_DBUF) {
            /* Planted bug: match newest buffer slot instead of oldest FIFO */
            match = (hi == st->hi0 && lo == st->lo0);
        } else {
            match = (hi == st->b_hi[0] && lo == st->b_lo[0]);
        }
        if (!match) {
            return;
        }
        int nb_hi[MAX_DBUF] = {0};
        int nb_lo[MAX_DBUF] = {0};
        for (int j = 0; j < ctx->d_buf - 1; j++) {
            nb_hi[j] = st->b_hi[j + 1];
            nb_lo[j] = st->b_lo[j + 1];
        }
        if (ctx->d_buf > 0) {
            nb_hi[ctx->d_buf - 1] = st->hi0;
            nb_lo[ctx->d_buf - 1] = st->lo0;
        }
        state_t nkey = pack_state(ctx, st->na, st->nc, st->np, nb_hi, nb_lo);
        uint32_t dst_idx = 0;
        if (hs_insert(st->hs, nkey, (uint32_t)(*st->q_tail), &dst_idx)) {
            if (*st->q_tail >= st->max_states) {
                *st->hit_cap = 1;
                return;
            }
            size_t pos = (*st->q_tail)++;
            dst_idx = (uint32_t)pos;
            st->queue[pos] = nkey;
            if (st->parent) {
                st->parent[pos] = st->cur_idx;
                st->col_used[pos] = (uint16_t)((st->hi0 << 8) | st->lo0);
            }
        }
        if (dst_idx == 0 && st->root_returns &&
            ctx->corrupt != CORRUPT_SKIP_ROOT_RETURN) {
            (*st->root_returns)++;
        }
        if (st->eb) {
            if (st->eb->n_edges < st->eb->cap_edges) {
                st->eb->edges_u[st->eb->n_edges] = st->cur_idx;
                st->eb->edges_v[st->eb->n_edges] = dst_idx;
                st->eb->n_edges++;
            }
        }
        return;
    }

    int b = ctx->base;
    int s = hi + lo;
    int req_c = st->c[t];
    int a_in = st->a[t];
    int lo_out = (s + a_in) % b;
    int a_next = (s + a_in) / b;

    for (int c_in = 0; c_in <= 1; c_in++) {
        if ((s + c_in) / b != req_c) {
            continue;
        }
        int hi_out = (s + c_in) % b;
        st->na[t] = a_next;
        st->nc[t] = c_in;
        st->np[t] = ctx->ov[t] ? hi_out : 0;
        int next_hi = ctx->ov[t] ? st->p[t] : hi_out;
        if (ctx->corrupt == CORRUPT_BAD_OV_SHIFT) {
            /* Planted bug: forget overflow high-digit shift */
            next_hi = hi_out;
        }
        dfs_phase(st, t + 1, next_hi, lo_out);
    }
}

typedef struct {
    size_t states;
    int max_depth;
    int capped;
    int prop_hits;
    uint32_t prop_amasks[32];
    int n_prop_amasks;
    int sym_hits[32];
    int witness_len;
    uint16_t witness_cols[128];
    int sym_witness_len;
    int sym_witness_d0;
    uint16_t sym_witness_cols[128];
} outer_res_t;

static outer_res_t run_outer_one(int base, int P, uint32_t ov_mask,
                                 size_t max_states, corrupt_t corrupt,
                                 hashset_t *hs, state_t *queue,
                                 uint32_t *parent, uint16_t *col_used) {
    actx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.base = base;
    ctx.P = P;
    ctx.d_buf = 0;
    ctx.corrupt = corrupt;
    for (int t = 0; t < P; t++) {
        ctx.ov[t] = (ov_mask >> t) & 1;
    }
    ctx.dbits = 1;
    while ((1 << ctx.dbits) < base) {
        ctx.dbits++;
    }

    int sym_valid[32] = {0};
    state_t sym_key[32] = {0};
    int dum[1] = {0};
    if (corrupt != CORRUPT_SKIP_SYM) {
        for (int d0 = 0; d0 < base; d0++) {
            int d = d0;
            int ok = 1;
            int ta[MAX_P], tc[MAX_P], tp[MAX_P];
            for (int t = 0; t < P; t++) {
                if (2 * d == base - 1) {
                    ok = 0;
                    break;
                }
                int h = (2 * d >= base) ? 1 : 0;
                int dn = (2 * d + h) % base;
                ta[t] = h;
                tc[t] = h;
                tp[t] = ctx.ov[t] ? dn : 0;
                d = dn;
            }
            if (ok && d == d0) {
                sym_valid[d0] = 1;
                sym_key[d0] = pack_state(&ctx, ta, tc, tp, dum, dum);
            }
        }
    }

    hs_clear(hs);
    int a0[MAX_P], c0[MAX_P], p0[MAX_P];
    for (int t = 0; t < P; t++) {
        a0[t] = 0;
        c0[t] = ctx.ov[t];
        p0[t] = ctx.ov[t] ? 1 : 0;
    }
    state_t root = pack_state(&ctx, a0, c0, p0, dum, dum);
    hs_insert(hs, root, 0, NULL);
    queue[0] = root;
    if (parent) {
        parent[0] = UINT32_MAX;
        col_used[0] = 0;
    }

    outer_res_t res;
    memset(&res, 0, sizeof(res));
    size_t q_head = 0;
    size_t q_tail = 1;
    size_t level_end = 1;
    int depth = 0;
    int hit_cap = 0;

    int a[MAX_P], c[MAX_P], p[MAX_P], b1[1] = {0}, b2[1] = {0};
    step_dfs_t st;
    memset(&st, 0, sizeof(st));
    st.ctx = &ctx;
    st.a = a;
    st.c = c;
    st.p = p;
    st.b_hi = b1;
    st.b_lo = b2;
    st.queue = queue;
    st.parent = parent;
    st.col_used = col_used;
    st.q_tail = &q_tail;
    st.max_states = max_states;
    st.hs = hs;
    st.eb = NULL;
    st.hit_cap = &hit_cap;

    while (q_head < q_tail && !hit_cap) {
        size_t cur_idx = q_head++;
        state_t cur_key = queue[cur_idx];
        unpack_state(&ctx, cur_key, a, c, p, b1, b2);
        res.max_depth = depth;

        if (depth >= 1) {
            int ok_p = 1;
            uint32_t am = 0;
            for (int t = 0; t < P; t++) {
                if (c[t] != 1 - a[t]) {
                    ok_p = 0;
                    break;
                }
                if (ctx.ov[t] && p[t] != (base - 1) * a[t]) {
                    ok_p = 0;
                    break;
                }
                if (a[t]) {
                    am |= (1U << t);
                }
            }
            if (ok_p) {
                res.prop_hits++;
                int seen_a = 0;
                for (int k = 0; k < res.n_prop_amasks; k++) {
                    if (res.prop_amasks[k] == am) {
                        seen_a = 1;
                        break;
                    }
                }
                if (!seen_a && res.n_prop_amasks < 32) {
                    res.prop_amasks[res.n_prop_amasks++] = am;
                }
                if (parent && res.witness_len == 0) {
                    uint16_t tmp[128];
                    int plen = 0;
                    size_t x = cur_idx;
                    while (parent[x] != UINT32_MAX && plen < 128) {
                        tmp[plen++] = col_used[x];
                        x = parent[x];
                    }
                    res.witness_len = plen;
                    for (int i = 0; i < plen; i++) {
                        res.witness_cols[i] = tmp[plen - 1 - i];
                    }
                }
            }
            for (int d0 = 0; d0 < base; d0++) {
                if (sym_valid[d0] && cur_key == sym_key[d0]) {
                    res.sym_hits[d0]++;
                    if (parent && res.sym_witness_len == 0) {
                        uint16_t tmp[128];
                        int plen = 0;
                        size_t x = cur_idx;
                        while (parent[x] != UINT32_MAX && plen < 128) {
                            tmp[plen++] = col_used[x];
                            x = parent[x];
                        }
                        res.sym_witness_len = plen;
                        res.sym_witness_d0 = d0;
                        for (int i = 0; i < plen; i++) {
                            res.sym_witness_cols[i] = tmp[plen - 1 - i];
                        }
                    }
                }
            }
        }

        st.cur_idx = (uint32_t)cur_idx;
        int hi_min = (depth == 0) ? 1 : 0;
        for (int hi = hi_min; hi < base && !hit_cap; hi++) {
            for (int lo = 0; lo < base && !hit_cap; lo++) {
                st.hi0 = hi;
                st.lo0 = lo;
                dfs_phase(&st, 0, hi, lo);
            }
        }
        if (q_head == level_end) {
            depth++;
            level_end = q_tail;
        }
    }

    res.states = q_tail;
    res.capped = hit_cap;
    return res;
}

static int run_junction_mode(int base, int P, uint32_t ov_mask,
                             uint32_t a_mask, int d_buf, size_t max_states,
                             corrupt_t corrupt) {
    hashset_t hs;
    if (hs_init(&hs, max_states, 1) != 0) {
        return 1;
    }
    state_t *queue = (state_t *)malloc(max_states * sizeof(state_t));
    uint32_t *parent = (uint32_t *)malloc(max_states * sizeof(uint32_t));
    uint16_t *col_used = (uint16_t *)malloc(max_states * sizeof(uint16_t));
    size_t cap_edges = max_states * 8;
    if (cap_edges > 64000000) {
        cap_edges = 64000000;
    }
    edge_buf_t eb;
    eb.edges_u = (uint32_t *)malloc(cap_edges * sizeof(uint32_t));
    eb.edges_v = (uint32_t *)malloc(cap_edges * sizeof(uint32_t));
    eb.n_edges = 0;
    eb.cap_edges = cap_edges;
    if (!queue || !parent || !col_used || !eb.edges_u || !eb.edges_v) {
        return 1;
    }

    actx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.base = base;
    ctx.P = P;
    ctx.d_buf = d_buf;
    ctx.corrupt = corrupt;
    for (int t = 0; t < P; t++) {
        ctx.ov[t] = (ov_mask >> t) & 1;
    }
    ctx.dbits = 1;
    while ((1 << ctx.dbits) < base) {
        ctx.dbits++;
    }

    int u0 = (base - 1) * ((a_mask >> (P - 1)) & 1);
    int v0 = (base - 1) - u0;

    int sym_valid[32] = {0};
    state_t sym_key[32] = {0};
    if (corrupt != CORRUPT_SKIP_SYM) {
        for (int d0 = 0; d0 < base; d0++) {
            int d = d0;
            int ok = 1;
            int ta[MAX_P], tc[MAX_P], tp[MAX_P], bhi[MAX_DBUF], blo[MAX_DBUF];
            for (int t = 0; t < P; t++) {
                if (2 * d == base - 1) {
                    ok = 0;
                    break;
                }
                int h = (2 * d >= base) ? 1 : 0;
                int dn = (2 * d + h) % base;
                ta[t] = h;
                tc[t] = h;
                tp[t] = ctx.ov[t] ? dn : 0;
                d = dn;
            }
            if (ok && d == d0) {
                for (int j = 0; j < d_buf; j++) {
                    bhi[j] = d0;
                    blo[j] = d0;
                }
                sym_valid[d0] = 1;
                sym_key[d0] = pack_state(&ctx, ta, tc, tp, bhi, blo);
            }
        }
    }

    int a0[MAX_P], c0[MAX_P], p0[MAX_P], bhi0[MAX_DBUF], blo0[MAX_DBUF];
    for (int t = 0; t < P; t++) {
        a0[t] = (a_mask >> t) & 1;
        c0[t] = 1 - a0[t];
        p0[t] = ctx.ov[t] ? (base - 1) * a0[t] : 0;
    }
    for (int j = 0; j < d_buf; j++) {
        bhi0[j] = u0;
        blo0[j] = v0;
    }

    hs_clear(&hs);
    state_t root = pack_state(&ctx, a0, c0, p0, bhi0, blo0);
    hs_insert(&hs, root, 0, NULL);
    queue[0] = root;
    parent[0] = UINT32_MAX;
    col_used[0] = 0;

    size_t q_head = 0;
    size_t q_tail = 1;
    size_t level_end = 1;
    int depth = 0;
    int max_depth = 0;
    int hit_cap = 0;
    int prop_same = 0;
    int prop_diff = 0;
    int sym_tot = 0;
    uint32_t first_inner_a = 0;
    int wit_len = 0;
    uint16_t wit_cols[128];

    int a[MAX_P], c[MAX_P], p[MAX_P], bhi[MAX_DBUF], blo[MAX_DBUF];
    step_dfs_t st;
    memset(&st, 0, sizeof(st));
    st.ctx = &ctx;
    st.a = a;
    st.c = c;
    st.p = p;
    st.b_hi = bhi;
    st.b_lo = blo;
    st.queue = queue;
    st.parent = parent;
    st.col_used = col_used;
    st.q_tail = &q_tail;
    st.max_states = max_states;
    st.hs = &hs;
    st.eb = &eb;
    st.root_returns = &prop_same;
    st.hit_cap = &hit_cap;

    while (q_head < q_tail && !hit_cap) {
        size_t cur_idx = q_head++;
        state_t cur_key = queue[cur_idx];
        unpack_state(&ctx, cur_key, a, c, p, bhi, blo);
        max_depth = depth;

        if (depth >= 1 && cur_key != root) {
            int ok_p = 1;
            uint32_t am = 0;
            for (int t = 0; t < P; t++) {
                if (c[t] != 1 - a[t] ||
                    (ctx.ov[t] && p[t] != (base - 1) * a[t])) {
                    ok_p = 0;
                    break;
                }
                if (a[t]) {
                    am |= (1U << t);
                }
            }
            if (ok_p) {
                int uin = (base - 1) * a[P - 1];
                int vin = (base - 1) - uin;
                int bok = 1;
                for (int j = 0; j < d_buf; j++) {
                    if (bhi[j] != uin || blo[j] != vin) {
                        bok = 0;
                        break;
                    }
                }
                if (bok && am != a_mask) {
                    if (prop_diff == 0) {
                        first_inner_a = am;
                    }
                    prop_diff++;
                    if (wit_len == 0) {
                        uint16_t tmp[128];
                        int pl = 0;
                        size_t x = cur_idx;
                        while (parent[x] != UINT32_MAX && pl < 128) {
                            tmp[pl++] = col_used[x];
                            x = parent[x];
                        }
                        wit_len = pl;
                        for (int i = 0; i < pl; i++) {
                            wit_cols[i] = tmp[pl - 1 - i];
                        }
                    }
                }
            }
            for (int d0 = 0; d0 < base; d0++) {
                if (sym_valid[d0] && cur_key == sym_key[d0]) {
                    sym_tot++;
                    if (wit_len == 0) {
                        uint16_t tmp[128];
                        int pl = 0;
                        size_t x = cur_idx;
                        while (parent[x] != UINT32_MAX && pl < 128) {
                            tmp[pl++] = col_used[x];
                            x = parent[x];
                        }
                        wit_len = pl;
                        for (int i = 0; i < pl; i++) {
                            wit_cols[i] = tmp[pl - 1 - i];
                        }
                    }
                }
            }
        }

        st.cur_idx = (uint32_t)cur_idx;
        for (int hi = 0; hi < base && !hit_cap; hi++) {
            for (int lo = 0; lo < base && !hit_cap; lo++) {
                if (cur_idx == 0 && hi == u0 && lo == v0) {
                    /* Skip root's trivial outer-run self-loop */
                    continue;
                }
                st.hi0 = hi;
                st.lo0 = lo;
                dfs_phase(&st, 0, hi, lo);
            }
        }
        if (q_head == level_end) {
            depth++;
            level_end = q_tail;
        }
    }

    /* Kahn's algorithm on reachable graph to check strict DAG vs cycle */
    int has_cycle = -1;
    if (!hit_cap && eb.n_edges < eb.cap_edges) {
        uint32_t *indeg = (uint32_t *)calloc(q_tail, sizeof(uint32_t));
        uint32_t *head_e = (uint32_t *)malloc(q_tail * sizeof(uint32_t));
        uint32_t *next_e = (uint32_t *)malloc(
            (eb.n_edges + 1) * sizeof(uint32_t)
        );
        uint32_t *dq = (uint32_t *)malloc(q_tail * sizeof(uint32_t));
        if (indeg && head_e && next_e && dq) {
            memset(head_e, 0xFF, q_tail * sizeof(uint32_t));
            for (size_t e = 0; e < eb.n_edges; e++) {
                uint32_t u = eb.edges_u[e];
                uint32_t v = eb.edges_v[e];
                indeg[v]++;
                next_e[e] = head_e[u];
                head_e[u] = (uint32_t)e;
            }
            size_t dh = 0;
            size_t dt = 0;
            for (size_t i = 0; i < q_tail; i++) {
                if (indeg[i] == 0) {
                    dq[dt++] = (uint32_t)i;
                }
            }
            size_t visited = 0;
            while (dh < dt) {
                uint32_t u = dq[dh++];
                visited++;
                for (uint32_t e = head_e[u]; e != UINT32_MAX; e = next_e[e]) {
                    uint32_t v = eb.edges_v[e];
                    if (--indeg[v] == 0) {
                        dq[dt++] = v;
                    }
                }
            }
            has_cycle = (visited < q_tail) ? 1 : 0;
        }
        free(indeg);
        free(head_e);
        free(next_e);
        free(dq);
    }

    printf("{\"mode\":\"junction\",\"base\":%d,\"period\":%d,"
           "\"ov_mask\":%u,\"a_mask\":%u,\"d_buf\":%d,"
           "\"states\":%zu,\"max_depth\":%d,\"capped\":%d,"
           "\"has_cycle\":%d,\"prop_same_hits\":%d,\"prop_diff_hits\":%d,"
           "\"first_inner_a_mask\":%u,\"sym_hits\":%d,\"witness_cols\":[",
           base, P, ov_mask, a_mask, d_buf, q_tail, max_depth, hit_cap,
           has_cycle, prop_same, prop_diff, first_inner_a, sym_tot);
    for (int i = 0; i < wit_len; i++) {
        printf("%s[%d,%d]", (i ? "," : ""), wit_cols[i] >> 8,
               wit_cols[i] & 0xFF);
    }
    printf("]}\n");

    free(eb.edges_u);
    free(eb.edges_v);
    free(col_used);
    free(parent);
    free(queue);
    hs_free(&hs);
    return 0;
}

static int g_close_e1_m0 = 0;

static int close_phase_dfs(const actx_t *ctx, int e, int layer,
                           const int *k_ov, const int *a, const int *c,
                           const int *p, const int *b_hi, const int *b_lo,
                           int t, int cur_hi, int cur_lo,
                           int *na, int *nc, int *np);

static int check_center_layer(const actx_t *ctx, int e, int layer,
                              const int *k_ov, const int *a, const int *c,
                              const int *p, const int *b_hi, const int *b_lo) {
    int na[MAX_P], nc[MAX_P], np[MAX_P];
    int rem_0 = e - 2 * layer;
    if (rem_0 == 1) {
        for (int m0 = 0; m0 < ctx->base; m0++) {
            g_close_e1_m0 = m0;
            if (close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                                0, m0, m0, na, nc, np)) {
                return 1;
            }
        }
        return 0;
    }
    return close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                           0, 0, 0, na, nc, np);
}

static int close_phase_dfs(const actx_t *ctx, int e, int layer,
                           const int *k_ov, const int *a, const int *c,
                           const int *p, const int *b_hi, const int *b_lo,
                           int t, int cur_hi, int cur_lo,
                           int *na, int *nc, int *np) {
    int P = ctx->P;
    int b = ctx->base;
    if (t == P) {
        int rem_P = ctx->d_buf * 2 + e - 2 * layer;
        if (rem_P >= 2) {
            if (cur_hi != b_hi[layer] || cur_lo != b_lo[layer]) {
                return 0;
            }
            return check_center_layer(ctx, e, layer + 1, k_ov, na, nc, np,
                                      b_hi, b_lo);
        }
        if (rem_P == 1) {
            return (cur_hi == g_close_e1_m0) ? 1 : 0;
        }
        return 1;
    }
    int rem_t = k_ov[t] + e - 2 * layer;
    if (rem_t < 0) {
        na[t] = 0;
        nc[t] = 0;
        np[t] = 0;
        return close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                               t + 1, 0, 0, na, nc, np);
    }
    if (rem_t == 0) {
        if (a[t] != c[t]) {
            return 0;
        }
        na[t] = 0;
        nc[t] = 0;
        np[t] = 0;
        int nh = ctx->ov[t] ? p[t] : 0;
        return close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                               t + 1, nh, nh, na, nc, np);
    }
    if (rem_t == 1) {
        int v = 2 * cur_hi + a[t];
        if (v / b != c[t]) {
            return 0;
        }
        int mo = v % b;
        na[t] = 0;
        nc[t] = 0;
        np[t] = 0;
        if (ctx->ov[t]) {
            return close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                                   t + 1, p[t], mo, na, nc, np);
        }
        return close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                               t + 1, mo, mo, na, nc, np);
    }
    int s = cur_hi + cur_lo;
    int lo_out = (s + a[t]) % b;
    int a_next = (s + a[t]) / b;
    for (int c_in = 0; c_in <= 1; c_in++) {
        if ((s + c_in) / b != c[t]) {
            continue;
        }
        int hi_out = (s + c_in) % b;
        na[t] = a_next;
        nc[t] = c_in;
        np[t] = ctx->ov[t] ? hi_out : 0;
        int nh = ctx->ov[t] ? p[t] : hi_out;
        if (close_phase_dfs(ctx, e, layer, k_ov, a, c, p, b_hi, b_lo,
                            t + 1, nh, lo_out, na, nc, np)) {
            return 1;
        }
    }
    return 0;
}

static int run_center_mode(int base, int P, uint32_t ov_mask, uint32_t a_mask,
                           size_t max_states, corrupt_t corrupt) {
    hashset_t hs;
    if (hs_init(&hs, max_states, 0) != 0) {
        return 1;
    }
    state_t *queue = (state_t *)malloc(max_states * sizeof(state_t));
    if (!queue) {
        return 1;
    }
    int pop = __builtin_popcount(ov_mask);
    actx_t ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.base = base;
    ctx.P = P;
    ctx.d_buf = pop / 2;
    ctx.corrupt = corrupt;
    ctx.dbits = 1;
    while ((1 << ctx.dbits) < base) {
        ctx.dbits++;
    }
    int k_ov[MAX_P + 1] = {0};
    for (int t = 0; t < P; t++) {
        ctx.ov[t] = (ov_mask >> t) & 1;
        k_ov[t + 1] = k_ov[t] + ctx.ov[t];
    }

    int u0 = (base - 1) * ((a_mask >> (P - 1)) & 1);
    int v0 = (base - 1) - u0;
    int a0[MAX_P], c0[MAX_P], p0[MAX_P], bhi0[MAX_DBUF], blo0[MAX_DBUF];
    for (int t = 0; t < P; t++) {
        a0[t] = (a_mask >> t) & 1;
        c0[t] = 1 - a0[t];
        p0[t] = ctx.ov[t] ? (base - 1) * a0[t] : 0;
    }
    for (int j = 0; j < ctx.d_buf; j++) {
        bhi0[j] = u0;
        blo0[j] = v0;
    }

    hs_clear(&hs);
    state_t root = pack_state(&ctx, a0, c0, p0, bhi0, blo0);
    hs_insert(&hs, root, 0, NULL);
    queue[0] = root;
    size_t q_head = 0;
    size_t q_tail = 1;
    size_t level_end = 1;
    int depth = 0;
    int max_depth = 0;
    int hit_cap = 0;
    int hits_e0 = 0;
    int hits_e1 = 0;

    int a[MAX_P], c[MAX_P], p[MAX_P], bhi[MAX_DBUF], blo[MAX_DBUF];
    step_dfs_t st;
    memset(&st, 0, sizeof(st));
    st.ctx = &ctx;
    st.a = a;
    st.c = c;
    st.p = p;
    st.b_hi = bhi;
    st.b_lo = blo;
    st.queue = queue;
    st.q_tail = &q_tail;
    st.max_states = max_states;
    st.hs = &hs;
    st.hit_cap = &hit_cap;

    while (q_head < q_tail && !hit_cap) {
        size_t idx = q_head++;
        unpack_state(&ctx, queue[idx], a, c, p, bhi, blo);
        max_depth = depth;
        if (check_center_layer(&ctx, 0, 0, k_ov, a, c, p, bhi, blo)) {
            hits_e0++;
        }
        if (check_center_layer(&ctx, 1, 0, k_ov, a, c, p, bhi, blo)) {
            hits_e1++;
        }
        for (int hi = 0; hi < base && !hit_cap; hi++) {
            for (int lo = 0; lo < base && !hit_cap; lo++) {
                st.hi0 = hi;
                st.lo0 = lo;
                dfs_phase(&st, 0, hi, lo);
            }
        }
        if (q_head == level_end) {
            depth++;
            level_end = q_tail;
        }
    }

    printf("{\"mode\":\"center\",\"base\":%d,\"period\":%d,\"ov_mask\":%u,"
           "\"a_mask\":%u,\"d_buf\":%d,\"states\":%zu,\"max_depth\":%d,"
           "\"capped\":%d,\"hits_e0\":%d,\"hits_e1\":%d}\n",
           base, P, ov_mask, a_mask, ctx.d_buf, q_tail, max_depth, hit_cap,
           hits_e0, hits_e1);

    free(queue);
    hs_free(&hs);
    return 0;
}

static void print_help(const char *prog) {
    printf("Usage: %s [OPTIONS]\n\n"
           "Exact multi-class carry-transducer automaton for Base-10 Lychrel no-go.\n\n"
           "Options (every option has a single-letter alias):\n"
           "  -M, --mode MODE          Mode: outer, census, junction, center\n"
           "  -b, --base BASE          Number base 2..32 (default: 10)\n"
           "  -p, --period PERIOD      Period P (or max period in census)\n"
           "  -q, --min-period MINP    Min period in census (default: 1)\n"
           "  -w, --ov-mask MASK       Overflow bitmask (uint32)\n"
           "  -a, --a-mask MASK        Outer PROP carry bitmask (uint32)\n"
           "  -d, --d-buf DBUF         FIFO shift buffer size (default: 1)\n"
           "  -s, --max-states MAXS    Max BFS states (default: 16000000)\n"
           "  -f, --full-ov FLAG       1 = include 2*Lambda > P in census\n"
           "  -x, --corrupt KIND       Planted bug: none, skip-sym,\n"
           "                           bad-ov-shift, bad-dbuf,\n"
           "                           skip-root-return\n"
           "  -h, --help               Show this help message and exit\n",
           prog);
}

int main(int argc, char **argv) {
    const char *mode = "outer";
    int base = 10;
    int period = 4;
    int min_period = 1;
    uint32_t ov_mask = 0xAU;
    uint32_t a_mask = 0xAU;
    int d_buf = 1;
    size_t max_states = 16000000;
    int full_ov = 1;
    corrupt_t corrupt = CORRUPT_NONE;

    static struct option long_opts[] = {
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

    int ch;
    while ((ch = getopt_long(
                argc, argv, "M:b:p:q:w:a:d:s:f:x:h", long_opts, NULL)) != -1) {
        switch (ch) {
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
            d_buf = atoi(optarg);
            break;
        case 's':
            max_states = (size_t)strtoull(optarg, NULL, 0);
            break;
        case 'f':
            full_ov = atoi(optarg);
            break;
        case 'x':
            if (strcmp(optarg, "none") == 0) {
                corrupt = CORRUPT_NONE;
            } else if (strcmp(optarg, "skip-sym") == 0) {
                corrupt = CORRUPT_SKIP_SYM;
            } else if (strcmp(optarg, "bad-ov-shift") == 0) {
                corrupt = CORRUPT_BAD_OV_SHIFT;
            } else if (strcmp(optarg, "bad-dbuf") == 0) {
                corrupt = CORRUPT_BAD_DBUF;
            } else if (strcmp(optarg, "skip-root-return") == 0) {
                corrupt = CORRUPT_SKIP_ROOT_RETURN;
            } else {
                fprintf(stderr, "Unknown corrupt mode: %s\n", optarg);
                return 2;
            }
            break;
        case 'h':
            print_help(argv[0]);
            return 0;
        default:
            return 2;
        }
    }

    if (base < 2 || base > 32 || period < 1 || period > MAX_P) {
        fprintf(stderr, "Invalid base or period\n");
        return 2;
    }

    if (strcmp(mode, "junction") == 0) {
        return run_junction_mode(base, period, ov_mask, a_mask, d_buf,
                                 max_states, corrupt);
    }
    if (strcmp(mode, "center") == 0) {
        return run_center_mode(base, period, ov_mask, a_mask, max_states,
                               corrupt);
    }

    hashset_t hs;
    int need_wit = (strcmp(mode, "outer") == 0);
    if (hs_init(&hs, max_states, 0) != 0) {
        return 1;
    }
    state_t *queue = (state_t *)malloc(max_states * sizeof(state_t));
    uint32_t *parent = need_wit
        ? (uint32_t *)malloc(max_states * sizeof(uint32_t))
        : NULL;
    uint16_t *col_used = need_wit
        ? (uint16_t *)malloc(max_states * sizeof(uint16_t))
        : NULL;
    if (!queue || (need_wit && (!parent || !col_used))) {
        return 1;
    }

    if (strcmp(mode, "outer") == 0) {
        outer_res_t r = run_outer_one(base, period, ov_mask, max_states,
                                      corrupt, &hs, queue, parent, col_used);
        int sym_sum = 0;
        for (int d = 0; d < base; d++) {
            sym_sum += r.sym_hits[d];
        }
        printf("{\"mode\":\"outer\",\"base\":%d,\"period\":%d,"
               "\"ov_mask\":%u,\"states\":%zu,\"max_depth\":%d,"
               "\"capped\":%d,\"prop_hits\":%d,\"sym_hits_total\":%d,"
               "\"prop_amasks\":[",
               base, period, ov_mask, r.states, r.max_depth, r.capped,
               r.prop_hits, sym_sum);
        for (int i = 0; i < r.n_prop_amasks; i++) {
            printf("%s%u", (i ? "," : ""), r.prop_amasks[i]);
        }
        printf("],\"sym_by_d\":[");
        for (int d = 0; d < base; d++) {
            printf("%s%d", (d ? "," : ""), r.sym_hits[d]);
        }
        printf("],\"witness_cols\":[");
        for (int i = 0; i < r.witness_len; i++) {
            printf("%s[%d,%d]", (i ? "," : ""), r.witness_cols[i] >> 8,
                   r.witness_cols[i] & 0xFF);
        }
        printf("],\"sym_witness_d0\":%d,\"sym_witness_cols\":[",
               r.sym_witness_d0);
        for (int i = 0; i < r.sym_witness_len; i++) {
            printf("%s[%d,%d]", (i ? "," : ""), r.sym_witness_cols[i] >> 8,
                   r.sym_witness_cols[i] & 0xFF);
        }
        printf("]}\n");
    } else if (strcmp(mode, "census") == 0) {
        printf("{\"mode\":\"census\",\"base\":%d,\"min_period\":%d,"
               "\"max_period\":%d,\"full_ov\":%d,\"rows\":[",
               base, min_period, period, full_ov);
        for (int P = min_period; P <= period; P++) {
            uint32_t limit = 1U << P;
            int necklaces = 0;
            int capped_cnt = 0;
            int prop_tot = 0;
            int sym_tot = 0;
            size_t max_st = 0;
            uint32_t hit_ov = 0;
            for (uint32_t m = 1; m < limit; m++) {
                if (!is_canonical_necklace(m, P)) {
                    continue;
                }
                int pop = __builtin_popcount(m);
                if (!full_ov && 2 * pop > P) {
                    continue;
                }
                necklaces++;
                outer_res_t r = run_outer_one(base, P, m, max_states, corrupt,
                                              &hs, queue, NULL, NULL);
                if (r.states > max_st) {
                    max_st = r.states;
                }
                if (r.capped) {
                    capped_cnt++;
                }
                if (r.prop_hits > 0) {
                    prop_tot += r.prop_hits;
                    hit_ov = m;
                }
                for (int d = 0; d < base; d++) {
                    sym_tot += r.sym_hits[d];
                }
            }
            printf("%s{\"period\":%d,\"necklaces\":%d,\"max_states\":%zu,"
                   "\"capped\":%d,\"prop_hits\":%d,\"sym_hits\":%d,"
                   "\"last_hit_ov_mask\":%u}",
                   (P > min_period ? "," : ""), P, necklaces, max_st,
                   capped_cnt, prop_tot, sym_tot, hit_ov);
        }
        printf("]}\n");
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode);
        return 2;
    }

    free(col_used);
    free(parent);
    free(queue);
    hs_free(&hs);
    return 0;
}
