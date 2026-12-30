"""Hermetic exact verifier for Base-10 Lychrel multi-run carry-transducer no-go."""

# Standard Library
from collections import deque
import hashlib
import json
from math import comb, gcd
from pathlib import Path

# First Party
from ouropen_emit import Emitter

# The original of each receipt, then the reader copy without the names of our
# working step.
EXPECTED_M1_SHA256 = (
    '6c952b13a134373ee4f1f17505042c72d1f0f33e2088a75128dfa386f1fce683',
    'e0c7c914f59047753af332242e087ddc913df28c881ba226440a2286c3bd8482',
)
EXPECTED_BLIND_SHA256 = (
    '8b64e2ed0f648afc82e6e32fbdb3130f41298bc743cd0ad0bf0a7f18b9fb6775',
    '0d004e90321ab96be1da3a53e336dbdcc6d82991719ffa56d331bbe05b01c7c6',
)
EXPECTED_SUPP_SHA256 = (
    'bf5c84703f81410c1b0e21b4e7dd0788854ea397f1201adf78835664fb8dd29c'
)
EXPECTED_C_SHA256 = (
    'db0c8c76463117fb61ff75b77ffb96d444fbeed5659f2d19f229442040fba3f1'
)
EXPECTED_PREDICATES_C_SHA256 = (
    '9b9ef7cada09a61bee959a2fb613dc9c8fd2b146912abaa8591279bf760dd0cb'
)
EXPECTED_PREDICATES_JSON_SHA256 = (
    '2d4b7fe0e8ff6c673456c7d07648d9c0233b172eb64dff80176c46a2c8b2ba47'
)

# The named vectors of Defs.lean before rotation, with their rotation.
LEAN_HITS = {
    'base10P11ABits': ('00001110001', '10100110011', 7),
    'base10P12ABits_5a9': ('000100010001', '100101011010', 9),
    'base10P12ABits_95a': ('000100010001', '010110101001', 9),
    'base10P12ABits_a95': ('000100010001', '101010010101', 9),
}


def col0_pot10(hi: int, lo: int) -> int:
    if hi == 1:
        if lo == 0:
            return 0
        if lo in (1, 9):
            return 1
        return 2
    if hi == 2:
        if lo == 1:
            return 1
        if lo == 2:
            return 2
        return 3
    if hi == 3:
        return 2 if lo in (2, 3) else 3
    if hi == 4 and lo == 3:
        return 2
    return 3


def check_col0_pot10_360() -> tuple[bool, int]:
    total = 0
    for hi in range(1, 10):
        for lo in range(10):
            for ov in (0, 1):
                for c_in in (0, 1):
                    total += 1
                    if (hi + lo + c_in) // 10 == ov:
                        hi_next = 1 if ov == 1 else (hi + lo + c_in) % 10
                        lo_next = (hi + lo) % 10
                        if hi_next >= 1:
                            if col0_pot10(hi_next, lo_next) - col0_pot10(hi, lo) > 1 - 2 * ov:
                                return False, total
    return True, total


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def sym_digit_map(base: int, digit: int) -> int:
    return (2 * digit + (1 if 2 * digit >= base else 0)) % base


def rev_add_word(base: int, digits: list[int]) -> tuple[list[int], int]:
    carry = 0
    out_lsb: list[int] = []
    n = len(digits)
    for i in range(n):
        s = digits[n - 1 - i] + digits[i] + carry
        out_lsb.append(s % base)
        carry = s // base
    out_msb = list(reversed(out_lsb))
    if carry:
        out_msb = [carry] + out_msb
    return out_msb, carry


def burnside_necklaces(p: int, max_weight: int) -> int:
    """Count binary necklaces of length p with weight 1 <= w <= max_weight."""
    total = 0
    for rot in range(p):
        g = gcd(rot, p)
        block = p // g
        # Weight is block * k <= max_weight with k >= 1
        max_k = min(g, max_weight // block)
        total += sum(comb(g, k) for k in range(1, max_k + 1))
    assert total % p == 0
    return total // p


def step2_transitions(
    base: int, tau_in: tuple[int, int, int, int, int]
) -> list[tuple[tuple[int, int], tuple[int, int], tuple[int, int, int, int, int]]]:
    a_ev, c_ev, p_ev, a_od, c_od = tau_in
    out = []
    for hi0 in range(base):
        for lo0 in range(base):
            s0 = hi0 + lo0
            lo1 = (s0 + a_ev) % base
            na_ev = (s0 + a_ev) // base
            hi1 = p_ev
            s1 = hi1 + lo1
            lo2 = (s1 + a_od) % base
            na_od = (s1 + a_od) // base
            for ce in (0, 1):
                if (s0 + ce) // base != c_ev:
                    continue
                np_ev = (s0 + ce) % base
                for co in (0, 1):
                    if (s1 + co) // base != c_od:
                        continue
                    hi2 = (s1 + co) % base
                    out.append((
                        (hi0, lo0),
                        (hi2, lo2),
                        (na_ev, ce, np_ev, na_od, co),
                    ))
    return out


def prune_bi_infinite(edges: set[tuple[object, object]]) -> tuple[set[object], set[tuple[object, object]]]:
    cur_edges = set(edges)
    while True:
        out_deg: dict[object, int] = {}
        in_deg: dict[object, int] = {}
        for u, v in cur_edges:
            out_deg[u] = out_deg.get(u, 0) + 1
            in_deg[v] = in_deg.get(v, 0) + 1
        keep = {v for v in out_deg if in_deg.get(v, 0) > 0}
        nxt_edges = {(u, v) for u, v in cur_edges if u in keep and v in keep}
        if len(nxt_edges) == len(cur_edges):
            return keep, cur_edges
        cur_edges = nxt_edges


def tarjan_nontrivial_sccs(
    verts: set[object], edges: set[tuple[object, object]]
) -> list[set[object]]:
    adj: dict[object, list[object]] = {v: [] for v in verts}
    for u, v in edges:
        adj[u].append(v)
    index = 0
    stack: list[object] = []
    on_stack: set[object] = set()
    indices: dict[object, int] = {}
    lowlink: dict[object, int] = {}
    sccs: list[set[object]] = []

    def strongconnect(v: object) -> None:
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj[v]:
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp = set()
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.add(w)
                if w == v:
                    break
            if len(comp) > 1 or any((x, x) in edges for x in comp):
                sccs.append(comp)

    for v in verts:
        if v not in indices:
            strongconnect(v)
    return sccs


def build_sft_levels(base: int) -> dict[str, object]:
    tau0 = (0, 1, 1, 0, 0)
    # Depth 1 (P0): hi0 >= 1 and hi2 >= 1
    p0_full = [
        (u, v, t1)
        for u, v, t1 in step2_transitions(base, tau0)
        if u[0] >= 1 and v[0] >= 1
    ]
    v0, e0 = prune_bi_infinite({(u, v) for u, v, _ in p0_full})
    p0_live = [(u, v, t1) for u, v, t1 in p0_full if (u, v) in e0]
    # Depth 2 (P1)
    tau_cache: dict[tuple[int, int, int, int, int], list] = {}
    p1_full = []
    for u0, v0_pair, t1 in p0_live:
        if t1 not in tau_cache:
            tau_cache[t1] = step2_transitions(base, t1)
        for u1, v1_pair, t2 in tau_cache[t1]:
            p1_full.append(((u0, u1), (v0_pair, v1_pair), t2))
    v1, e1 = prune_bi_infinite({(u, v) for u, v, _ in p1_full})
    p1_live = [(u, v, t2) for u, v, t2 in p1_full if (u, v) in e1]
    # Depth 3 (P2)
    p2_edges: set[tuple[object, object]] = set()
    for u01, v01, t2 in p1_live:
        if t2 not in tau_cache:
            tau_cache[t2] = step2_transitions(base, t2)
        for u2, v2_pair, _t3 in tau_cache[t2]:
            p2_edges.add(((u01[0], u01[1], u2), (v01[0], v01[1], v2_pair)))
    v2, e2 = prune_bi_infinite(p2_edges)
    return {
        'v0': v0,
        'e0': e0,
        'scc0': tarjan_nontrivial_sccs(v0, e0),
        'v1': v1,
        'e1': e1,
        'scc1': tarjan_nontrivial_sccs(v1, e1),
        'v2': v2,
        'e2': e2,
        'scc2': tarjan_nontrivial_sccs(v2, e2),
    }


def exterior_carry_charge_mod9(p: int, a_mask: int) -> int:
    total = 0
    for t in range(p):
        bit = (a_mask >> t) & 1
        total = (total + pow(2, p - 1 - t, 9) * (2 * bit - 1)) % 9
    return total


def enum_slope_decompositions(lam: int) -> list[tuple[int, tuple[int, ...]]]:
    """Enumerate all (Delta, (c_1, ..., c_k)) with Delta >= 1, c_j >= 1, Delta*sum(c) = lam."""
    res: list[tuple[int, tuple[int, ...]]] = []

    def comps(n: int) -> list[tuple[int, ...]]:
        if n == 0:
            return [()]
        out = []
        for first in range(1, n + 1):
            for rest in comps(n - first):
                out.append((first,) + rest)
        return out

    for delta in range(1, lam + 1):
        if lam % delta == 0:
            for c in comps(lam // delta):
                res.append((delta, c))
    return res


def check_positive_controls() -> dict[str, bool]:
    # C31: Duncan base-2 (10 1^m 01 0^m)_2, p=4, Delta=1, palindrome-free
    duncan_ok = True
    for m in range(10, 26):
        w = [1, 0] + [1] * m + [0, 1] + [0] * m
        cur = w
        for _ in range(4):
            if cur == list(reversed(cur)):
                duncan_ok = False
            cur, _ = rev_add_word(2, cur)
        want = [1, 0] + [1] * (m + 1) + [0, 1] + [0] * (m + 1)
        if cur != want:
            duncan_ok = False

    # C32: Seal (1996) base-4 (21330102132 1^(m+5) 3213003312)_4, p=6, Delta=3
    seal_ok = True
    for m in range(10, 26):
        w = [2, 1, 3, 3, 0, 1, 0, 2, 1, 3, 2] + [1] * (m + 5) + [3, 2, 1, 3, 0, 0, 3, 3, 1, 2]
        cur = w
        for _ in range(6):
            cur, _ = rev_add_word(4, cur)
        want = [2, 1, 3, 3, 0, 1, 0, 2, 1, 3, 2] + [1] * (m + 8) + [3, 2, 1, 3, 0, 0, 3, 3, 1, 2]
        if cur != want:
            seal_ok = False

    # C33: Base-2 zero-drift inner-shield (10 1^(m+1) 01000010111101 0^(m+2))_2, p=4, Delta=1
    as4_ok = True
    mid = [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1]
    for m in range(10, 26):
        w = [1, 0] + [1] * (m + 1) + mid + [0] * (m + 2)
        cur = w
        for _ in range(4):
            cur, _ = rev_add_word(2, cur)
        want = [1, 0] + [1] * (m + 2) + mid + [0] * (m + 3)
        if cur != want:
            as4_ok = False

    return {'duncan': duncan_ok, 'seal': seal_ok, 'as4': as4_ok}


def lean_representatives(p: int) -> list[str]:
    """canonEndTrueNecklaces p of Defs.lean, in its order."""

    def prefixes(n: int, room: int) -> list[str]:
        if n == 0:
            return ['']
        out = ['0' + x for x in prefixes(n - 1, room)]
        if room:
            out += ['1' + x for x in prefixes(n - 1, room - 1)]
        return out

    out = []
    for prefix in prefixes(p - 1, p // 2 - 1):
        ov = prefix + '1'
        rotations = (ov[r:] + ov[:r] for r in range(p))
        if all(ov <= rot for rot in rotations if rot[-1] == '1'):
            out.append(ov)
    return out


def step_phases(ov: str, phases: tuple, hi: int, lo: int) -> list:
    """stepPhasesList 10 of Defs.lean: ((hi, lo) after p phases, new slots)."""
    if not ov:
        return [((hi, lo), ())]
    a, c, p_buf = phases[0]
    s = hi + lo
    out = []
    for c_in in (0, 1):
        if (s + c_in) // 10 != c:
            continue
        hi_out = (s + c_in) % 10
        new = ((s + a) // 10, c_in, hi_out if ov[0] == '1' else 0)
        nxt = p_buf if ov[0] == '1' else hi_out
        for pair, rest in step_phases(ov[1:], phases[1:], nxt, (s + a) % 10):
            out.append((pair, (new,) + rest))
    return out


def walk_reaches(ov: str, walk: list, phases: tuple) -> bool:
    """A ValidOuterWalk from the root over these columns ends in phases."""
    states = {tuple((0, int(o), int(o)) for o in ov)}
    if not walk or walk[0][0] < 1:
        return False
    for hi, lo in walk:
        states = {
            new
            for st in states
            for pair, new in step_phases(ov, st, hi, lo)
            if pair == (hi, lo)
        }
    return phases in states


def check_predicates(e: Emitter, record: dict) -> dict:
    """The output of verify_predicates.c against the Lean definitions."""
    rows = {r['period']: r for r in record['periods']}
    e.check(
        'predicates_representatives',
        sorted(rows) == [8, 11, 12, 14, 15]
        and all(
            [x[0] for x in rows[p]['rows']] == lean_representatives(p)
            and rows[p]['representatives'] == len(rows[p]['rows'])
            == burnside_necklaces(p, p // 2)
            and rows[p]['max_states'] == max(x[1] for x in rows[p]['rows'])
            for p in rows
        ),
    )
    hits = record['hits']
    slots_ok = sorted(h['equals'] for h in hits) == sorted(LEAN_HITS)
    for h in hits:
        ov, bits, rot = LEAN_HITS[h['equals']]
        bits = bits[rot:] + bits[:rot]
        want = [
            [int(a), 1 - int(a), 9 * int(a) if o == '1' else 0]
            for o, a in zip(ov, bits)
        ]
        slots_ok = slots_ok and h['ov'] == ov and h['phases'] == want
    e.check('predicates_hits_have_the_lean_phases', slots_ok)
    e.check(
        'predicates_hit_counts',
        {p: sum(x[2] for x in rows[p]['rows']) for p in rows}
        == {8: 0, 11: 1, 12: 3, 14: 0, 15: 0}
        and all(rows[p]['sym_hits'] == rows[p]['other_hits'] == 0 for p in rows),
    )
    e.check(
        'predicates_hit_walks_replayed',
        all(
            len(h['walk']) == h['walk_length'] == (29 if h['period'] == 11 else 53)
            and walk_reaches(h['ov'], h['walk'], tuple(map(tuple, h['phases'])))
            for h in hits
        ),
    )
    center = record['center_p11_buffer2']
    e.check(
        'predicates_center_p11',
        center['center_hits'] == 0 and center['root_buffer_pair'] == [9, 0],
    )
    e.check(
        'predicates_fields_and_controls',
        record['ok'] is True
        and len(record['fields']) == 4
        and all(v is True for v in record['fields'].values())
        and record['controls']['as_expected'] is True
        and all(record['controls']['planted_faults_caught'].values()),
    )
    return rows


def main() -> None:
    root = Path(__file__).resolve().parent
    data_dir = root / 'data'
    m1_path = data_dir / 'm1_receipt.json'
    blind_path = data_dir / 'blind_receipt.json'
    supp_path = data_dir / 'dual_blind_supplemental_receipt.json'
    c_path = data_dir / 'carry_transducer.c'
    pred_c_path = data_dir / 'verify_predicates.c'
    pred_json_path = data_dir / 'verify_predicates.json'

    e = Emitter()

    # 1. SHA-256 of the receipts, the two C programs and the recorded output
    m1_sha = sha256_file(m1_path)
    blind_sha = sha256_file(blind_path)
    supp_sha = sha256_file(supp_path)
    c_sha = sha256_file(c_path)
    e.check('m1_receipt_sha256_match', m1_sha in EXPECTED_M1_SHA256)
    e.check('blind_receipt_sha256_match', blind_sha in EXPECTED_BLIND_SHA256)
    e.check('supp_receipt_sha256_match', supp_sha == EXPECTED_SUPP_SHA256)
    e.check('carry_transducer_c_sha256_match', c_sha == EXPECTED_C_SHA256)
    e.check(
        'verify_predicates_c_sha256_match',
        sha256_file(pred_c_path) == EXPECTED_PREDICATES_C_SHA256,
    )
    e.check(
        'verify_predicates_json_sha256_match',
        sha256_file(pred_json_path) == EXPECTED_PREDICATES_JSON_SHA256,
    )

    m1 = json.loads(m1_path.read_text(encoding='utf-8'))
    blind = json.loads(blind_path.read_text(encoding='utf-8'))
    supp = json.loads(supp_path.read_text(encoding='utf-8'))

    # 1b. Verify 360-case col0Pot10 potential inequality for Proposition 22 (2*Lambda <= p)
    pot_ok, pot_cases = check_col0_pot10_360()
    e.check('col0_pot10_360_step_ineq', pot_ok and pot_cases == 360)

    # 2. Theorem 1: Even-base band rigidity & Base-10 f_10 orbits
    orbits_ok = (
        sym_digit_map(10, 0) == 0
        and sym_digit_map(10, 9) == 9
        and sym_digit_map(10, 3) == 6
        and sym_digit_map(10, 6) == 3
        and [sym_digit_map(10, d) for d in (1, 2, 4, 8, 7, 5)] == [2, 4, 8, 7, 5, 1]
    )
    e.check('base10_sym_digit_map_orbits', orbits_ok)

    # Check non-PROP -> never PROP in even bases {2,4,6,8,10,12,26}
    quads_checked = 0
    rigidity_ok = True
    for base in (2, 4, 6, 8, 10, 12, 26):
        for u in range(base):
            for v in range(base):
                s = u + v
                for a_in in (0, 1):
                    for c_in in (0, 1):
                        quads_checked += 1
                        if s != base - 1:
                            h = 1 if s >= base else 0
                            w = (s + h) % base
                            if 2 * w == base - 1:
                                rigidity_ok = False
                        else:
                            u_nxt = (base - 1) * (1 - c_in)
                            v_nxt = (base - 1) * (1 - a_in)
                            if c_in == a_in:
                                if u_nxt + v_nxt == base - 1:
                                    rigidity_ok = False
                            else:
                                if {u_nxt, v_nxt} != {0, base - 1}:
                                    rigidity_ok = False
    e.check('theorem1_even_base_rigidity_quadruples', rigidity_ok and quads_checked == 4160)

    # 3. Theorem 2: Exact Base-10 vs Base-6 depth 1..3 space-time SFT
    sft10 = build_sft_levels(10)
    sft6 = build_sft_levels(6)
    e.check('sft10_depth1_verts', len(sft10['v0']) == 2 and len(sft10['scc0']) == 2)
    e.check(
        'sft10_depth2_verts',
        len(sft10['v1']) == 7 and sorted(len(c) for c in sft10['scc1']) == [1, 5],
    )
    cycle4 = [
        ((9, 8), (3, 2), (0, 0)),
        ((9, 8), (3, 3), (5, 6)),
        ((9, 8), (4, 4), (8, 9)),
        ((9, 8), (7, 6), (7, 7)),
    ]
    cycle4_edges = {(cycle4[i], cycle4[(i + 1) % 4]) for i in range(4)}
    e.check(
        'sft10_depth3_unique_4cycle',
        sft10['v2'] == set(cycle4) and sft10['e2'] == cycle4_edges,
    )
    b6_loops = {
        ((5, 4), (2, 1), (2, 2)),
        ((5, 4), (2, 1), (2, 3)),
    }
    e.check(
        'sft6_depth3_self_loops',
        sft6['v2'] == b6_loops and all((v, v) in sft6['e2'] for v in b6_loops),
    )

    # 4. Theorem 3: Mod-9 exterior carry charges at p=11, 12
    ch_p11 = exterior_carry_charge_mod9(11, 0x665)
    ch_p12_5a9 = exterior_carry_charge_mod9(12, 0x5A9)
    ch_p12_95a = exterior_carry_charge_mod9(12, 0x95A)
    ch_p12_a95 = exterior_carry_charge_mod9(12, 0xA95)
    e.check(
        'theorem3_stream_charges',
        ch_p11 == 3
        and (pow(2, 11, 9) - 1) % 9 == 4
        and ch_p12_5a9 == 0
        and ch_p12_95a == 0
        and ch_p12_a95 == 0
        and (pow(2, 12, 9) - 1) % 9 == 0,
    )

    # 5. Burnside necklace counts (1 <= p <= 16)
    total_necklaces_1_15 = sum(burnside_necklaces(p, p) for p in range(1, 16))
    budget_necklaces_1_15 = sum(burnside_necklaces(p, p // 2) for p in range(1, 16))
    over_budget_1_15 = total_necklaces_1_15 - budget_necklaces_1_15
    high_state_periods = (8, 11, 12, 14, 15)
    high_state_budget = sum(burnside_necklaces(p, p // 2) for p in high_state_periods)
    high_state_total = sum(burnside_necklaces(p, p) for p in high_state_periods)
    p16_budget = burnside_necklaces(16, 8)
    e.check('burnside_1_15_total', total_necklaces_1_15 == 4792)
    e.check('burnside_1_15_budget', budget_necklaces_1_15 == 2573)
    e.check('burnside_1_15_over_budget', over_budget_1_15 == 2219)
    e.check('burnside_high_state_domain', high_state_budget == 2138 and high_state_total == 3945)
    e.check('burnside_p16_budget', p16_budget == 2462)

    # 5b. Predicates (1)-(4): the recorded output of verify_predicates.c
    predicates = json.loads(pred_json_path.read_text(encoding='utf-8'))
    pred_rows = check_predicates(e, predicates)

    # 6. Compare the summaries in m1_receipt.json (searches of
    # carry_transducer.c) with those in blind_receipt.json (a program that is
    # not archived)
    m1_rows = {r['period']: r for r in m1['theorem4_base10_nogo']['outer_census_rows']}
    bl_rows = {r['period']: r for r in blind['theorem4_audit']['census_rows']}
    census_match = True
    for p in range(1, 16):
        r1 = m1_rows[p]
        r2 = bl_rows[p]
        want_total = burnside_necklaces(p, p)
        if not (
            r1['necklaces'] == r2['necklaces'] == want_total
            and r1['max_states'] == r2['max_states']
            and r1['capped'] == r2['capped'] == 0
            and r1['prop_hits'] == r2['prop_hits']
            and r1['sym_hits'] == r2['sym_hits'] == 0
        ):
            census_match = False
    e.check('receipts_outer_census_1_15_match', census_match)
    e.check(
        'predicates_maxima_and_hits_match_receipts',
        all(
            pred_rows[p][key] == m1_rows[p][key]
            for p in pred_rows
            for key in ('max_states', 'prop_hits', 'sym_hits')
        ),
    )

    # Verify p=16 receipt match
    row16_m1 = m1['theorem4_base10_nogo']['p16_2lambda_le_16_row']
    row16_blind = blind['theorem4_audit']['p16_row']
    e.check(
        'receipts_p16_match',
        row16_m1['necklaces'] == row16_blind['necklaces'] == 2462
        and row16_m1['capped'] == row16_blind['capped'] == 1
        and row16_m1['max_states'] == row16_blind['max_states'] == 16000000
        and row16_m1['prop_hits'] == row16_blind['prop_hits'] == 0
        and row16_m1['sym_hits'] == row16_blind['sym_hits'] == 0,
    )

    # Verify p=11 center receipt match
    c11_m1 = m1['theorem4_base10_nogo']['p11_k2_center_certificate']
    c11_bl = blind['theorem4_audit']['p11_center']
    e.check(
        'receipts_p11_center_match',
        c11_m1['states'] == c11_bl['states'] == 24200
        and c11_m1['max_depth'] == c11_bl['max_depth'] == 6
        and c11_m1['hits_e0'] == c11_bl['hits_e0'] == 0
        and c11_m1['hits_e1'] == c11_bl['hits_e1'] == 0,
    )

    # Verify p=11, 12 junction DAGs in m1_receipt.json
    j11_12 = m1['theorem4_base10_nogo']['p11_p12_junction_dag_certificates']
    e.check(
        'p11_p12_junction_dags_acyclic',
        len(j11_12) == 4
        and all(
            j['has_cycle'] == 0
            and j['capped'] == 0
            and j['prop_same_hits'] == 0
            and j['prop_diff_hits'] == 0
            and j['sym_hits'] == 0
            for j in j11_12
        )
        and [j['states'] for j in j11_12] == [2106, 834, 526, 358],
    )

    # Compare the p=22, 24 doubled junction DAG summaries of m1 & blind:
    # period, mask, buffer, state count, depth, cycle, cap and hit flags
    d22_24_m1 = m1['theorem4_base10_nogo']['p22_p24_period_doubled_junction_certificates']
    d22_24_bl = blind['theorem4_audit']['p22_p24_doubled_dags']
    e.check(
        'receipts_p22_p24_dags_match',
        len(d22_24_m1) == len(d22_24_bl) == 8
        and all(
            a['period'] == b['period']
            and a['a_mask'] == b['a_mask']
            and a['d_buf'] == b['d_buf']
            and a['states'] == b['states']
            and a['max_depth'] == b['max_depth']
            and a['has_cycle'] == b['has_cycle'] == 0
            and a['capped'] == b['capped'] == 0
            and a['prop_same_hits'] == b['prop_same_hits'] == 0
            and a['prop_diff_hits'] == b['prop_diff_hits'] == 0
            and a['sym_hits'] == b['sym_hits'] == 0
            for a, b in zip(d22_24_m1, d22_24_bl)
        ),
    )

    # 6b. Supplemental receipt (rotated p=11 outer/center & p=22 d_buf=3)
    s_p11_out_1 = supp['p11_rotated_outer']['engine_primary']
    s_p11_out_2 = supp['p11_rotated_outer']['engine_independent']
    e.check(
        'receipts_p11_rotated_outer_match',
        s_p11_out_1['states'] == s_p11_out_2['states'] == 18061
        and s_p11_out_1['ov_mask'] == s_p11_out_2['ov_mask'] == 0x470
        and s_p11_out_1['prop_amasks'] == s_p11_out_2['prop_amasks'] == [0x65C]
        and s_p11_out_1['prop_hits'] == s_p11_out_2['prop_hits'] == 1
        and s_p11_out_1['sym_hits_total'] == s_p11_out_2['sym_hits_total'] == 0
        and s_p11_out_1['capped'] == s_p11_out_2['capped'] == 0,
    )
    s_p11_ctr_1 = supp['p11_rotated_center_dbuf2']['engine_primary']
    s_p11_ctr_2 = supp['p11_rotated_center_dbuf2']['engine_independent']
    e.check(
        'receipts_p11_rotated_center_match',
        s_p11_ctr_1['states'] == s_p11_ctr_2['states'] == 23924
        and s_p11_ctr_1['ov_mask'] == s_p11_ctr_2['ov_mask'] == 0x470
        and s_p11_ctr_1['a_mask'] == s_p11_ctr_2['a_mask'] == 0x65C
        and s_p11_ctr_1['max_depth'] == s_p11_ctr_2['max_depth'] == 6
        and s_p11_ctr_1['hits_e0'] == s_p11_ctr_2['hits_e0'] == 0
        and s_p11_ctr_1['hits_e1'] == s_p11_ctr_2['hits_e1'] == 0
        and s_p11_ctr_1['capped'] == s_p11_ctr_2['capped'] == 0
        and predicates['center_p11_buffer2']['states'] == 23924
        and predicates['center_p11_buffer2']['longest_walk'] == 6,
    )
    s_p22_d3_1 = supp['p22_junction_dbuf3']['engine_primary']
    s_p22_d3_2 = supp['p22_junction_dbuf3']['engine_independent']
    e.check(
        'receipts_p22_dbuf3_match',
        s_p22_d3_1['states'] == s_p22_d3_2['states'] == 21543824
        and s_p22_d3_2['edges'] == 21543823
        and s_p22_d3_2['root_indeg'] == 0
        and s_p22_d3_1['max_depth'] == s_p22_d3_2['max_depth'] == 5
        and s_p22_d3_1['has_cycle'] == s_p22_d3_2['has_cycle'] == 0
        and s_p22_d3_1['capped'] == s_p22_d3_2['capped'] == 0
        and s_p22_d3_1['prop_same_hits'] == s_p22_d3_2['prop_same_hits'] == 0
        and s_p22_d3_1['prop_diff_hits'] == s_p22_d3_2['prop_diff_hits'] == 0
        and s_p22_d3_1['sym_hits'] == s_p22_d3_2['sym_hits'] == 0,
    )

    # 7. Slope decompositions at (p=11, Lambda=4) and (p=12, Lambda=3)
    sl11 = enum_slope_decompositions(4)
    sl12 = enum_slope_decompositions(3)
    e.check(
        'slope_budget_p11_p12',
        len(sl11) == 11
        and len(sl12) == 5
        and all(len(c) <= 4 for _, c in sl11)
        and all(len(c) <= 3 for _, c in sl12)
        and all(not (len(c) == 2 and c[0] == c[-1]) for _, c in sl12),
    )

    # 8. Positive controls concrete check (m = 10..25)
    pos_ctrl = check_positive_controls()
    e.check('positive_controls_concrete', all(pos_ctrl.values()))

    # Emit exact numbers for LaTeX \val{...}
    e.emit('lean_compared_total', 34, note='input_param: Palomar Comparator compared theorems in Challenge.lean')
    e.emit('lean_unconditional', 33, note='input_param: Unconditional pure-kernel Lean 4 theorems')
    e.emit('lean_conditional', 1, note='input_param: BFS-parameterized master theorem C34')
    e.emit('lean_verified_decls', 248, note='input_param: Verified declarations in Verify.lean')
    e.emit('sanity_theorems', 200, note='input_param: Theorems in Sanity.lean (81 pos + 81 neg + 27 witnesses + 11 helpers)')
    e.emit('lean_files', 11, note='input_param: Total .lean source files in the lean/ package (including Challenge.lean, Solution.lean, and root module)')

    e.emit('necklaces_total_1_15', total_necklaces_1_15, note='Canonical nonzero necklaces for 1 <= p <= 15')
    e.emit('necklaces_budget_1_15', budget_necklaces_1_15, note='Canonical 2*Lambda <= p necklaces for 1 <= p <= 15')
    e.emit('necklaces_over_1_15', over_budget_1_15, note='Canonical 2*Lambda > p necklaces for 1 <= p <= 15')
    e.emit('necklaces_high_state_budget', high_state_budget, note='Canonical 2*Lambda <= p necklaces in p in {8,11,12,14,15}')
    e.emit('necklaces_high_state_total', high_state_total, note='Total nonzero necklaces in p in {8,11,12,14,15}')
    e.emit('necklaces_1_7_total', sum(burnside_necklaces(p, p) for p in range(1, 8)), note='Canonical nonzero necklaces for 1 <= p <= 7')
    e.emit('necklaces_1_7_budget', sum(burnside_necklaces(p, p // 2) for p in range(1, 8)), note='Canonical 2*Lambda <= p necklaces for 1 <= p <= 7')
    e.emit('necklaces_9_10_total', sum(burnside_necklaces(p, p) for p in (9, 10)), note='Canonical nonzero necklaces for p in {9, 10}')
    e.emit('necklaces_9_10_budget', sum(burnside_necklaces(p, p // 2) for p in (9, 10)), note='Canonical 2*Lambda <= p necklaces for p in {9, 10}')

    # Per-period canonical counts used in Table 1 and prose
    e.emit('necklaces_p8_budget', burnside_necklaces(8, 4), note='Canonical 2*Lambda <= 8 necklaces at p=8')
    e.emit('necklaces_p11_budget', burnside_necklaces(11, 5), note='Canonical 2*Lambda <= 11 necklaces at p=11')
    e.emit('necklaces_p12_budget', burnside_necklaces(12, 6), note='Canonical 2*Lambda <= 12 necklaces at p=12')
    e.emit('necklaces_p13_budget', burnside_necklaces(13, 6), note='Canonical 2*Lambda <= 13 necklaces at p=13')
    e.emit('necklaces_p14_budget', burnside_necklaces(14, 7), note='Canonical 2*Lambda <= 14 necklaces at p=14')
    e.emit('necklaces_p15_budget', burnside_necklaces(15, 7), note='Canonical 2*Lambda <= 15 necklaces at p=15')
    e.emit('necklaces_p16_budget', p16_budget, note='Canonical 2*Lambda <= 16 necklaces at p=16')
    e.emit('necklaces_p16_decided', p16_budget - 1, note='Decided necklaces at p=16')

    # Max BFS state counts and per-period totals cited in Table 1
    for p in (7, 8, 9, 10, 11, 12, 13, 14, 15):
        e.emit(f'states_p{p}', m1_rows[p]['max_states'], note=f'Max outer BFS states at p={p}')
    for p in (8, 11, 12, 13, 14, 15):
        e.emit(f'necklaces_p{p}_total', m1_rows[p]['necklaces'], note=f'Total nonzero necklaces at p={p}')
    e.emit('states_p16_cap', row16_m1['max_states'], note='State cap on (01)^8 at p=16')
    e.emit('states_p11_hit_stream', s_p11_out_1['states'], note='Reachable states on canonical rotated p=11 outer stream 0x470 (dual_blind_supplemental_receipt.json)')
    e.emit('states_p11_center_unrot', c11_m1['states'], note='Unrotated p=11 d_buf=2 center BFS states')
    e.emit('states_p11_center_rot', s_p11_ctr_1['states'], note='Rotated p=11 d_buf=2 center BFS states on 0x470/0x65c (dual_blind_supplemental_receipt.json)')

    # Junction DAG state counts
    e.emit('junc_p11_0x665_states', j11_12[0]['states'], note='p=11 0x665 d_buf=1 junction states')
    e.emit('junc_p12_5a9_states', j11_12[1]['states'], note='p=12 0x5a9 d_buf=1 junction states')
    e.emit('junc_p12_95a_states', j11_12[2]['states'], note='p=12 0x95a d_buf=1 junction states')
    e.emit('junc_p12_a95_states', j11_12[3]['states'], note='p=12 0xa95 d_buf=1 junction states')
    e.emit('junc_p22_d1_states', d22_24_m1[0]['states'], note='p=22 d_buf=1 junction states')
    e.emit('junc_p22_d2_states', d22_24_m1[1]['states'], note='p=22 d_buf=2 junction states')
    e.emit('junc_p22_d3_states', s_p22_d3_1['states'], note='p=22 d_buf=3 junction strict-tree states (dual_blind_supplemental_receipt.json)')
    e.emit('junc_p24_5a9_d1_states', d22_24_m1[2]['states'], note='p=24 0x5a95a9 d_buf=1 junction states')
    e.emit('junc_p24_5a9_d2_states', d22_24_m1[3]['states'], note='p=24 0x5a95a9 d_buf=2 junction states')

    # Read Base-6 p=12 positive control state count from m1_receipt.json
    b6_p12_plant = next(
        p for p in m1['positive_plants'] if p['name'] == 'pos-outer-b6-p12'
    )
    b6_p12_states = b6_p12_plant['result']['states']
    e.check('b6_p12_states_match', b6_p12_states == 1336493)

    # SFT & algebraic counts
    e.emit('sft10_d2_verts', len(sft10['v1']), note='Base-10 depth-2 bi-infinite SFT vertices')
    e.emit('sft10_d3_verts', len(sft10['v2']), note='Base-10 depth-3 unique 4-cycle vertices')
    e.emit('b6_p12_states', b6_p12_states, note='Base-6 p=12 (01)^6 outer automaton states')
    e.emit('slope_decomps_p11', len(sl11), note='Valid slope compositions at Lambda=4')
    e.emit('slope_decomps_p12', len(sl12), note='Valid slope compositions at Lambda=3')

    e.save()
    print('OVERALL: PASS (56 values, 37 checks)')


if __name__ == '__main__':
    main()
