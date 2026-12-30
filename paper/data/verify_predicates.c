/* Decides the four finite-automaton statements that Theorem 4 of the paper
 * assumes: the fields of HighStateAutomatonCerts10Spec in
 * LychrelBase10NoGo/Defs.lean.
 *
 * Every function below is written from the Lean definition of the same name:
 * stepPhasesList, outerStep, junctionStep, outerRootState, isOuterPropHit,
 * buildSymPhasesAux, isOuterSymHit, junctionRootState, addLSBAux,
 * stepCenterPhases, isCenterHit, rotateList, genBitVecs, boolListLe,
 * isCanonEndTrue and canonEndTrueNecklaces.  Nothing is taken from
 * carry_transducer.c, whose representatives are the smallest integer masks.
 * Here the representatives are Lean's: the lexicographically smallest
 * rotation among those that end in true.
 *
 * A search visits every state reachable by a non-empty walk, tests every one
 * of them, and prints every hit with a shortest walk and all phase slots
 * [a, c, p].  The root carries its own flag, because its first column obeys
 * another rule; a root state met again later counts as an ordinary state.
 *
 * Build:  cc -O2 -std=c11 -o verify_predicates verify_predicates.c
 * Run:    ./verify_predicates > verify_predicates.json
 * Exit:   0 if the four statements hold and every control is as expected,
 *         1 if not, 2 for a usage or capacity fault.
 */

#include <getopt.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXP 16
#define MAXBUF 2
#define MAXSTATES 3000000u
#define TABLE (1u << 23)
#define MAXHITS 4096

typedef unsigned __int128 key_t128;

typedef struct {
    int a, c, p;
} slot_t;

typedef struct {
    slot_t ph[MAXP];
    int fifo[MAXBUF][2];
} state_t;

/* Planted faults, used only by the controls. */
enum {
    PLANT_NONE,
    PLANT_OVERFLOW,   /* the new leading digit is not shifted in */
    PLANT_NO_SYM,     /* the symmetric targets are left out */
    PLANT_CENTER,     /* the center test ignores the carry out */
    PLANT_UNROTATED   /* the named carry vectors are not rotated */
};
static int plant = PLANT_NONE;

static int base, P, dbuf;
static int ov[MAXP];

static key_t128 *keys;
static uint32_t *slot_of, *stamp, *parent;
static uint16_t *column;
static uint32_t now, count;

static void die(const char *text)
{
    fprintf(stderr, "verify_predicates: %s\n", text);
    exit(2);
}

/* ---- reached states ---------------------------------------------------- */

static key_t128 pack(const state_t *s)
{
    key_t128 k = 0;
    for (int t = 0; t < P; t++)
        k = (k << 6) | (key_t128)(s->ph[t].a << 5 | s->ph[t].c << 4
                                  | s->ph[t].p);
    for (int j = 0; j < dbuf; j++)
        k = (k << 8) | (key_t128)(s->fifo[j][0] << 4 | s->fifo[j][1]);
    return k;
}

static void unpack(key_t128 k, state_t *s)
{
    memset(s, 0, sizeof *s);
    for (int j = dbuf - 1; j >= 0; j--, k >>= 8) {
        s->fifo[j][0] = (int)(k >> 4) & 15;
        s->fifo[j][1] = (int)k & 15;
    }
    for (int t = P - 1; t >= 0; t--, k >>= 6) {
        s->ph[t].a = (int)(k >> 5) & 1;
        s->ph[t].c = (int)(k >> 4) & 1;
        s->ph[t].p = (int)k & 15;
    }
}

static uint32_t lookup(key_t128 k, int *fresh)
{
    uint64_t h = (uint64_t)k * 0x9E3779B97F4A7C15ull
               ^ ((uint64_t)(k >> 64) + 0x632BE59BD9B4E019ull)
                 * 0xD6E8FEB86659FD93ull;
    h ^= h >> 31;
    h *= 0xBF58476D1CE4E5B9ull;
    h ^= h >> 29;
    uint32_t i = (uint32_t)h & (TABLE - 1);
    while (stamp[i] == now) {
        if (keys[slot_of[i]] == k) {
            *fresh = 0;
            return slot_of[i];
        }
        i = (i + 1) & (TABLE - 1);
    }
    if (count >= MAXSTATES)
        die("more states than the table holds");
    stamp[i] = now;
    slot_of[i] = count;
    keys[count] = k;
    *fresh = 1;
    return count++;
}

/* ---- stepPhasesList with outerStep and junctionStep -------------------- */

static const state_t *from;
static state_t next;
static int hi0, lo0;
static uint32_t from_index;

static void step_phases(int t, int hi, int lo)
{
    if (t == P) {
        /* outerStep and the empty-buffer case of junctionStep compare with
         * the column itself, junctionStep otherwise with the oldest pair. */
        int whi = dbuf ? from->fifo[0][0] : hi0;
        int wlo = dbuf ? from->fifo[0][1] : lo0;
        if (hi != whi || lo != wlo)
            return;
        for (int j = 0; j + 1 < dbuf; j++) {
            next.fifo[j][0] = from->fifo[j + 1][0];
            next.fifo[j][1] = from->fifo[j + 1][1];
        }
        if (dbuf) {
            next.fifo[dbuf - 1][0] = hi0;
            next.fifo[dbuf - 1][1] = lo0;
        }
        int fresh;
        uint32_t i = lookup(pack(&next), &fresh);
        if (fresh) {
            parent[i] = from_index;
            column[i] = (uint16_t)(hi0 << 8 | lo0);
        }
        return;
    }
    const slot_t *ph = &from->ph[t];
    int s = hi + lo;
    int lo_out = (s + ph->a) % base;
    int a_next = (s + ph->a) / base;
    for (int c_in = 0; c_in <= 1; c_in++) {
        if ((s + c_in) / base != ph->c)
            continue;
        int hi_out = (s + c_in) % base;
        next.ph[t].a = a_next;
        next.ph[t].c = c_in;
        next.ph[t].p = ov[t] ? hi_out : 0;
        int next_hi = ov[t] && plant != PLANT_OVERFLOW ? ph->p : hi_out;
        step_phases(t + 1, next_hi, lo_out);
    }
}

#define ROOT 0xFFFFFFFFu

/* All successors of one state.  junction: the root may not read (u0, v0);
 * outer: the root may not read a zero leading digit. */
static void expand(const state_t *s, uint32_t index, int junction, int u0,
                   int v0)
{
    int is_root = index == ROOT;
    from = s;
    from_index = index;
    for (hi0 = 0; hi0 < base; hi0++)
        for (lo0 = 0; lo0 < base; lo0++) {
            if (is_root && !junction && hi0 < 1)
                continue;
            if (is_root && junction && hi0 == u0 && lo0 == v0)
                continue;
            step_phases(0, hi0, lo0);
        }
}

/* ---- targets ------------------------------------------------------------ */

static int is_prop_hit(const state_t *s)
{
    for (int t = 0; t < P; t++) {
        const slot_t *ph = &s->ph[t];
        if (ph->c != 1 - ph->a || (ov[t] && ph->p != (base - 1) * ph->a))
            return 0;
    }
    return 1;
}

/* buildSymPhasesAux and outerSymTarget: 1 and the target if d0 returns. */
static int sym_target(int d0, state_t *s)
{
    int d = d0;
    memset(s, 0, sizeof *s);
    for (int t = 0; t < P; t++) {
        if (2 * d == base - 1)
            return 0;
        int h = base <= 2 * d;
        d = (2 * d + h) % base;
        s->ph[t] = (slot_t){h, h, ov[t] ? d : 0};
    }
    return d == d0;
}

static int same_phases(const state_t *x, const state_t *y)
{
    for (int t = 0; t < P; t++)
        if (x->ph[t].a != y->ph[t].a || x->ph[t].c != y->ph[t].c
            || x->ph[t].p != y->ph[t].p)
            return 0;
    return 1;
}

static int is_sym_hit(const state_t *s)
{
    state_t want;
    if (plant == PLANT_NO_SYM)
        return 0;
    for (int d0 = 0; d0 < base; d0++)
        if (sym_target(d0, &want) && same_phases(&want, s))
            return 1;
    return 0;
}

/* stepCenterPhases on a middle slice of 0 or 1 digits, then the comparison
 * of isCenterHit with buffer ++ slice ++ mirrored buffer. */
static int center_slice(const state_t *s, int odd, int z0)
{
    int cur[MAXP + 2], n = odd;
    if (odd)
        cur[0] = z0;
    for (int t = 0; t < P; t++) {
        int out[MAXP + 2], carry = s->ph[t].a;
        /* addLSBAux b cur.reverse cur a: column i adds the i-th digit from
         * the right to the i-th digit from the left. */
        for (int i = 0; i < n; i++) {
            int v = cur[n - 1 - i] + cur[i] + carry;
            out[n - 1 - i] = v % base;
            carry = v / base;
        }
        if (carry != s->ph[t].c && plant != PLANT_CENTER)
            return 0;
        int m = 0;
        if (ov[t])
            cur[m++] = s->ph[t].p;
        for (int i = 0; i < n; i++)
            cur[m++] = out[i];
        n = m;
    }
    if (n != 2 * dbuf + odd)
        return 0;
    for (int j = 0; j < dbuf; j++)
        if (cur[j] != s->fifo[j][0] || cur[n - 1 - j] != s->fifo[j][1])
            return 0;
    return !odd || cur[dbuf] == z0;
}

static int is_center_hit(const state_t *s)
{
    if (center_slice(s, 0, 0))
        return 1;
    for (int z0 = 0; z0 < base; z0++)
        if (center_slice(s, 1, z0))
            return 1;
    return 0;
}

/* ---- roots -------------------------------------------------------------- */

static void outer_root(state_t *s)
{
    memset(s, 0, sizeof *s);
    for (int t = 0; t < P; t++)
        s->ph[t] = (slot_t){0, ov[t], ov[t]};
}

static void junction_root(const int *abits, int buffer, state_t *s)
{
    int u0 = (base - 1) * abits[P - 1];
    memset(s, 0, sizeof *s);
    for (int t = 0; t < P; t++)
        s->ph[t] = (slot_t){abits[t], 1 - abits[t],
                            ov[t] ? (base - 1) * abits[t] : 0};
    for (int j = 0; j < buffer; j++) {
        s->fifo[j][0] = u0;
        s->fifo[j][1] = base - 1 - u0;
    }
}

/* ---- searches ------------------------------------------------------------ */

typedef struct {
    uint32_t states;      /* the root and all other states reached */
    int prop, sym, n;     /* number of states that hit */
    uint32_t hit[MAXHITS];
    uint8_t kind[MAXHITS]; /* 1 PROP, 2 SYM, 3 both */
} found_t;

static int walk_length(uint32_t i)
{
    int n = 1;
    while (parent[i] != ROOT) {
        i = parent[i];
        n++;
    }
    return n;
}

static void begin(int buffer)
{
    dbuf = buffer;
    count = 0;
    if (++now == 0)
        die("too many searches");
}

static void search_outer(found_t *f)
{
    state_t root, s;
    int root_seen = 0;
    begin(0);
    memset(f, 0, sizeof *f);
    outer_root(&root);
    key_t128 root_key = pack(&root);
    expand(&root, ROOT, 0, 0, 0);
    for (uint32_t i = 0; i < count; i++) {
        unpack(keys[i], &s);
        root_seen |= keys[i] == root_key;
        int kind = is_prop_hit(&s) | is_sym_hit(&s) << 1;
        if (kind) {
            if (f->n == MAXHITS)
                die("more hits than the list holds");
            f->prop += kind & 1;
            f->sym += kind >> 1;
            f->kind[f->n] = (uint8_t)kind;
            f->hit[f->n++] = i;
        }
        expand(&s, i, 0, 0, 0);
    }
    f->states = count + !root_seen;
}

typedef struct {
    uint32_t states;
    int hits, longest, u0, v0;
} center_t;

static void search_center(const int *abits, int buffer, int u0, int v0,
                          center_t *r)
{
    state_t root, s;
    int root_seen = 0;
    begin(buffer);
    memset(r, 0, sizeof *r);
    junction_root(abits, buffer, &root);
    r->u0 = root.fifo[0][0];
    r->v0 = root.fifo[0][1];
    key_t128 root_key = pack(&root);
    r->hits = is_center_hit(&root); /* the empty walk is allowed here */
    expand(&root, ROOT, 1, u0, v0);
    for (uint32_t i = 0; i < count; i++) {
        unpack(keys[i], &s);
        root_seen |= keys[i] == root_key;
        r->hits += is_center_hit(&s) && keys[i] != root_key;
        expand(&s, i, 1, u0, v0);
    }
    r->states = count + !root_seen;
    /* breadth first: the last state has the longest shortest walk */
    r->longest = count ? walk_length(count - 1) : 0;
}

/* ---- representatives ----------------------------------------------------- */

/* boolListLe (own) (rotateList own r) for equal lengths */
static int le_rotation(const int *own, int r)
{
    for (int i = 0; i < P; i++) {
        int x = own[i], y = own[(i + r) % P];
        if (x != y)
            return x < y;
    }
    return 1;
}

static int is_canon_end_true(const int *own)
{
    for (int r = 0; r < P; r++)
        if (own[(P - 1 + r) % P] && !le_rotation(own, r))
            return 0;
    return 1;
}

/* genBitVecs: the prefixes in Lean's order, at most `room` entries true */
static void each_vector(int t, int room, void (*use)(void *), void *arg)
{
    if (t == P - 1) {
        ov[t] = 1;
        if (is_canon_end_true(ov))
            use(arg);
        return;
    }
    ov[t] = 0;
    each_vector(t + 1, room, use, arg);
    if (room > 0) {
        ov[t] = 1;
        each_vector(t + 1, room - 1, use, arg);
    }
}

static void each_representative(int period, void (*use)(void *), void *arg)
{
    P = period;
    if (P >= 2)
        each_vector(0, P / 2 - 1, use, arg);
}

/* ---- the named vectors of Defs.lean -------------------------------------- */

static void rotate_list(const int *xs, int rot, int *out)
{
    for (int i = 0; i < P; i++)
        out[i] = xs[(i + (plant == PLANT_UNROTATED ? 0 : rot)) % P];
}

static const int OV11[11] = {0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1};
static const int A11[11] = {1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1};
static const int OV12[12] = {0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1};
static const int A12[3][12] = {
    {1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0},
    {0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1},
    {1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1}};
static const char *NAME12[3] = {"base10P12ABits_5a9", "base10P12ABits_95a",
                                "base10P12ABits_a95"};

/* The name of the vector whose phases equal those of s, or NULL. */
static const char *named(const state_t *s)
{
    int abits[MAXP];
    state_t want;
    if (P == 11 && !memcmp(ov, OV11, sizeof OV11)) {
        rotate_list(A11, 7, abits);
        junction_root(abits, 0, &want);
        return same_phases(s, &want) ? "base10P11ABits" : NULL;
    }
    if (P == 12 && !memcmp(ov, OV12, sizeof OV12))
        for (int k = 0; k < 3; k++) {
            rotate_list(A12[k], 9, abits);
            junction_root(abits, 0, &want);
            if (same_phases(s, &want))
                return NAME12[k];
        }
    return NULL;
}

/* ---- censuses ------------------------------------------------------------ */

typedef struct {
    int quiet, first_row, first_hit;
    int representatives, prop, sym, hits, unnamed, hitting;
    unsigned names;  /* which named vectors were met */
    uint32_t most;
    unsigned long long total;
    FILE *hitfile;
} census_t;

static void print_ov(FILE *out)
{
    for (int t = 0; t < P; t++)
        fputc('0' + ov[t], out);
}

static void print_hit(FILE *out, const found_t *f, int k, const char *name)
{
    state_t s;
    uint32_t i = f->hit[k];
    int n = walk_length(i), at = n;
    int *walk = malloc((size_t)n * sizeof *walk);
    if (!walk)
        die("no memory");
    unpack(keys[i], &s);
    for (uint32_t j = i; at > 0; j = parent[j])
        walk[--at] = column[j];
    fprintf(out, "{\"base\":%d,\"period\":%d,\"ov\":\"", base, P);
    print_ov(out);
    fprintf(out, "\",\"kind\":\"%s\",\"equals\":",
            f->kind[k] == 1 ? "PROP" : f->kind[k] == 2 ? "SYM" : "PROP+SYM");
    if (name)
        fprintf(out, "\"%s\"", name);
    else
        fputs("null", out);
    fputs(",\n  \"phases\":[", out);
    for (int t = 0; t < P; t++)
        fprintf(out, "%s[%d,%d,%d]", t ? "," : "", s.ph[t].a, s.ph[t].c,
                s.ph[t].p);
    fprintf(out, "],\n  \"walk_length\":%d,\"walk\":[", n);
    for (int j = 0; j < n; j++)
        fprintf(out, "%s[%d,%d]", j ? "," : "", walk[j] >> 8, walk[j] & 255);
    fputs("]}", out);
    free(walk);
}

static found_t found;

static void census_one(void *arg)
{
    census_t *c = arg;
    state_t s;
    search_outer(&found);
    c->representatives++;
    c->prop += found.prop;
    c->sym += found.sym;
    c->hits += found.n;
    c->hitting += found.n > 0;
    c->total += found.states;
    if (found.states > c->most)
        c->most = found.states;
    if (!c->quiet) {
        printf("%s", c->first_row ? "" : ",");
        if (c->representatives % 5 == 1)
            printf("\n   ");
        printf("[\"");
        print_ov(stdout);
        printf("\",%u,%d]", found.states, found.n);
        c->first_row = 0;
    }
    for (int k = 0; k < found.n; k++) {
        unpack(keys[found.hit[k]], &s);
        const char *name = base == 10 ? named(&s) : NULL;
        c->unnamed += name == NULL;
        if (name)
            c->names |= 1u << (P == 11 ? 3 : name == NAME12[0] ? 0
                                             : name == NAME12[1] ? 1 : 2);
        if (c->hitfile) {
            fputs(c->first_hit ? "\n  " : ",\n  ", c->hitfile);
            print_hit(c->hitfile, &found, k, name);
            c->first_hit = 0;
        }
    }
}

static census_t census(int b, int period, int rows, FILE *hitfile,
                       int *first_hit)
{
    census_t c;
    memset(&c, 0, sizeof c);
    base = b;
    c.quiet = !rows;
    c.first_row = 1;
    c.first_hit = first_hit ? *first_hit : 1;
    c.hitfile = hitfile;
    each_representative(period, census_one, &c);
    if (first_hit)
        *first_hit = c.first_hit;
    return c;
}

/* ---- controls ------------------------------------------------------------ */

/* base10P11DetWitness and base10P12DetWitness, columns only */
static const int W11[29][2] = {
    {1,0},{0,3},{2,5},{6,1},{1,4},{4,1},{1,6},{6,3},{3,9},{9,2},{2,1},{0,2},
    {3,3},{3,0},{9,6},{5,2},{2,0},{0,7},{7,4},{4,8},{8,3},{3,2},{3,1},{1,5},
    {5,9},{0,9},{0,9},{0,4},{4,0}};
static const int W12[53][2] = {
    {1,0},{0,5},{4,6},{6,6},{6,7},{8,2},{3,0},{0,7},{7,7},{7,4},{3,1},{0,2},
    {3,0},{1,8},{7,8},{7,0},{1,8},{8,7},{6,5},{6,8},{8,5},{5,8},{9,5},{5,0},
    {0,5},{5,7},{6,0},{9,6},{6,0},{0,7},{6,5},{5,7},{7,1},{2,2},{3,1},{1,8},
    {7,9},{8,0},{0,2},{2,8},{9,6},{6,7},{6,6},{7,5},{5,6},{5,7},{8,9},{0,4},
    {4,1},{1,3},{4,3},{2,0},{9,0}};

/* Reads the columns from the root, keeping every state they allow, and
 * counts the final states that hit. */
static int replay(int period, const int *own, const int (*w)[2], int n)
{
    static state_t now_at[4096], then[4096];
    int m = 1, hits = 0;
    base = 10;
    P = period;
    memcpy(ov, own, (size_t)P * sizeof *ov);
    outer_root(&now_at[0]);
    for (int k = 0; k < n; k++) {
        begin(0);
        for (int j = 0; j < m; j++) {
            if (k == 0 && w[0][0] < 1)
                return 0;
            from = &now_at[j];
            from_index = ROOT;
            hi0 = w[k][0];
            lo0 = w[k][1];
            step_phases(0, hi0, lo0);
        }
        if (count > 4096)
            die("too many states in a replay");
        for (uint32_t j = 0; j < count; j++)
            unpack(keys[j], &then[j]);
        m = (int)count;
        memcpy(now_at, then, (size_t)m * sizeof *then);
    }
    for (int j = 0; j < m; j++)
        hits += is_prop_hit(&now_at[j]) || is_sym_hit(&now_at[j]);
    return hits;
}

/* Base 2, period 4: every outer PROP hit is taken as an exterior, and the
 * center test runs behind it with buffer 1. */
static int base2_center_hits;

static void base2_one(void *arg)
{
    int abits[16][MAXP], n = 0, sum = 0;
    state_t s;
    (void)arg;
    search_outer(&found);
    for (int t = 0; t < P; t++)
        sum += ov[t];
    if (sum != 2)
        return;
    for (int k = 0; k < found.n && n < 16; k++)
        if (found.kind[k] & 1) {
            unpack(keys[found.hit[k]], &s);
            for (int t = 0; t < P; t++)
                abits[n][t] = s.ph[t].a;
            n++;
        }
    for (int k = 0; k < n; k++) {
        center_t r;
        int u0 = (base - 1) * abits[k][P - 1];
        search_center(abits[k], 1, u0, base - 1 - u0, &r);
        base2_center_hits += r.hits;
    }
}

static int base2_control(void)
{
    base = 2;
    base2_center_hits = 0;
    each_representative(4, base2_one, NULL);
    return base2_center_hits;
}

static center_t field4(void)
{
    int abits[MAXP];
    center_t r;
    base = 10;
    P = 11;
    memcpy(ov, OV11, sizeof OV11);
    rotate_list(A11, 7, abits);
    search_center(abits, 2, 9, 0, &r);
    return r;
}

static const char *yes(int x)
{
    return x ? "true" : "false";
}

static void copy_file(FILE *in, FILE *out)
{
    int ch;
    rewind(in);
    while ((ch = fgetc(in)) != EOF)
        fputc(ch, out);
}

static int run(int rows, int controls)
{
    static const int FIELDS[5] = {8, 11, 12, 14, 15};
    static const int EMPTY[10] = {1, 2, 3, 4, 5, 6, 7, 9, 10, 13};
    int good = 1, first_hit = 1, f1 = 1, f2 = 0, f3 = 0;
    FILE *hits = tmpfile();
    if (!hits)
        die("no temporary file");
    printf("{\"program\":\"verify_predicates.c\",\n"
           " \"decides\":\"HighStateAutomatonCerts10Spec\",\n"
           " \"representatives\":\"canonEndTrueNecklaces\",\n"
           " \"periods\":[");
    for (int k = 0; k < 5; k++) {
        printf("%s\n  {\"period\":%d", k ? "," : "", FIELDS[k]);
        if (rows)
            printf(",\"rows\":[");
        census_t c = census(10, FIELDS[k], rows, hits, &first_hit);
        printf("%s,\n   \"representatives\":%d,\"max_states\":%u,"
               "\"sum_states\":%llu,\"prop_hits\":%d,\"sym_hits\":%d,"
               "\"hitting_representatives\":%d,\"other_hits\":%d}",
               rows ? "]" : "", c.representatives, c.most, c.total, c.prop,
               c.sym, c.hitting, c.unnamed);
        if (FIELDS[k] == 11)
            f2 = c.unnamed == 0;
        else if (FIELDS[k] == 12)
            f3 = c.unnamed == 0;
        else
            f1 = f1 && c.hits == 0;
    }
    printf("],\n \"hits\":[");
    copy_file(hits, stdout);
    center_t r = field4();
    int f4 = r.hits == 0 && r.u0 == 9 && r.v0 == 0;
    printf("],\n \"center_p11_buffer2\":{\"states\":%u,\"longest_walk\":%d,"
           "\"root_buffer_pair\":[%d,%d],\"center_hits\":%d},\n",
           r.states, r.longest, r.u0, r.v0, r.hits);
    printf(" \"fields\":{\"outer_p8_p14_p15_empty\":%s,"
           "\"outer_p11_unique\":%s,\"outer_p12_unique\":%s,"
           "\"p11_center_empty\":%s}", yes(f1), yes(f2), yes(f3), yes(f4));
    good = f1 && f2 && f3 && f4;
    if (controls) {
        int ok = 1;
        printf(",\n \"controls\":{\n  \"periods_without_hits\":[");
        for (int k = 0; k < 10; k++) {
            census_t c = census(10, EMPTY[k], 0, NULL, NULL);
            printf("%s\n   {\"period\":%d,\"representatives\":%d,"
                   "\"max_states\":%u,\"hits\":%d}", k ? "," : "", EMPTY[k],
                   c.representatives, c.most, c.hits);
            ok = ok && c.hits == 0;
        }
        int w11 = replay(11, OV11, W11, 29), w12 = replay(12, OV12, W12, 53);
        printf("],\n  \"witness_29_columns_hits\":%d,"
               "\"witness_53_columns_hits\":%d,\n", w11, w12);
        census_t s4 = census(4, 6, 0, NULL, NULL);
        int c2 = base2_control();
        base = 6;
        P = 12;
        for (int t = 0; t < P; t++)
            ov[t] = t & 1;
        search_outer(&found);
        int b6 = found.prop;
        printf("  \"base4_period6_sym_hits\":%d,"
               "\"base2_period4_center_hits\":%d,\n"
               "  \"base6_period12_alternating\":{\"states\":%u,"
               "\"prop_hits\":%d},\n", s4.sym, c2, found.states, b6);
        ok = ok && w11 > 0 && w12 > 0 && s4.sym > 0 && c2 > 0 && b6 == 8;

        plant = PLANT_OVERFLOW;
        int p1 = replay(11, OV11, W11, 29) == 0
              && replay(12, OV12, W12, 53) == 0;
        plant = PLANT_NO_SYM;
        int p2 = census(4, 6, 0, NULL, NULL).sym != s4.sym;
        plant = PLANT_CENTER;
        int p3 = base2_control() != c2;
        plant = PLANT_UNROTATED;
        int p4 = census(10, 11, 0, NULL, NULL).unnamed > 0
              && census(10, 12, 0, NULL, NULL).unnamed > 0;
        plant = PLANT_NONE;
        printf("  \"planted_faults_caught\":{\"leading_digit_not_shifted\":%s,"
               "\"symmetric_targets_left_out\":%s,"
               "\"center_carry_ignored\":%s,"
               "\"named_vectors_not_rotated\":%s},\n",
               yes(p1), yes(p2), yes(p3), yes(p4));
        ok = ok && p1 && p2 && p3 && p4;
        printf("  \"as_expected\":%s}", yes(ok));
        good = good && ok;
    }
    printf(",\n \"ok\":%s}\n", yes(good));
    return good ? 0 : 1;
}

int main(int argc, char **argv)
{
    static const struct option LONG[] = {
        {"brief", no_argument, NULL, 'b'},
        {"no-controls", no_argument, NULL, 'n'},
        {"help", no_argument, NULL, 'h'},
        {NULL, 0, NULL, 0}};
    int ch, rows = 1, controls = 1;
    while ((ch = getopt_long(argc, argv, "bnh", LONG, NULL)) != -1) {
        if (ch == 'b')
            rows = 0;
        else if (ch == 'n')
            controls = 0;
        else {
            fprintf(ch == 'h' ? stdout : stderr,
                    "usage: verify_predicates [-b] [-n] [-h]\n"
                    "  -b, --brief        leave out the row of each "
                    "representative\n"
                    "  -n, --no-controls  decide the four statements only\n"
                    "  -h, --help         show this text\n");
            return ch == 'h' ? 0 : 2;
        }
    }
    keys = malloc(MAXSTATES * sizeof *keys);
    parent = malloc(MAXSTATES * sizeof *parent);
    column = malloc(MAXSTATES * sizeof *column);
    slot_of = malloc(TABLE * sizeof *slot_of);
    stamp = calloc(TABLE, sizeof *stamp);
    if (!keys || !parent || !column || !slot_of || !stamp)
        die("no memory");
    return run(rows, controls);
}
