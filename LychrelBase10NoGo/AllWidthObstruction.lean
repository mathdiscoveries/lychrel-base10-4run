/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo.Defs
public import LychrelBase10NoGo.BandRigidity
public import LychrelBase10NoGo.SpaceTimeSFT
public import LychrelBase10NoGo.ModNineCharge
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 4 & Shadow `as4`: Universal Carry-Transducer Semantics & All-Width Base-10 No-Go (`1 ≤ p ≤ 15`)

Formalizes the universal outside-in column carry transducer (`CarryTransducer`, `outerStep`,
`junctionStep`) matching `m1-report.md` §3–§5 (`m1_automaton.c`) and Shadow `as4` (`report.md`,
`verify_as4.py`), proves **100% unconditional soundness** linking closed unfolded `k`-run (`k ≥ 1`)
periodic reverse-and-add templates across **arbitrary unbounded finite block widths**
`|A_0|, ..., |A_k| ∈ ℕ` to finite-automaton boundary-to-boundary walks, and verifies the
`1 ≤ p ≤ 15` obstruction suite and positive calibration controls in Lean's kernel (**zero**
`native_decide`, **zero** `set_option`).

Summary of main theorems proved in this module:
1. **Universal Carry-Budget Inequality (`base10_two_lambda_le_period`, ALL `p ≥ 1`)**:
   Every valid closed Base-10 `k`-run (`k ≥ 1`) periodic template satisfies `2 * Λ ≤ p`
   (`2 * (∑_{j=1}^k c_j) * Δ ≤ p`), eliminating `p = 1` immediately (`base10_no_krun_period_1`)
   and eliminating **all `2,219` overflow necklaces with `2Λ > p` across `1 ≤ p ≤ 15`** (and for
   all `p ≥ 1`) via a closed-form column-0 potential.
2. **Carry-Transducer Soundness (`outer_rotation_soundness`, ALL even `b ≥ 2`, ALL `p ≥ 1`)**:
   Every valid closed `k`-run template (`k ≥ 1`, arbitrary unequal `|A_0| ≠ |A_k|`, arbitrary
   positive slopes) induces a non-empty `ValidOuterWalk` from `outerRootState` to an `OUTER_PROP` or
   `OUTER_SYM` target state on every cyclic rotation of its overflow vector.
3. **Pure-Kernel Exhaustion of 10 Complete Periods (`base10_no_krun_small_tree_periods`,
   `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}` — 100% UNCONDITIONAL)** + **`p = 8` Non-`(01)^4`
   (`base10_p8_non_alt01_outer_empty`)**:
   Unconditional kernel proof (`decide`, zero `native_decide`) across **all `435` canonical
   end-`true` necklaces with `2Λ ≤ p` (`Λ ≥ 1`)** at `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`
   that **no** valid closed Base-10 `k`-run template of **any** block widths exists at any of those
   10 periods, plus `21 / 22` canonical necklaces with `2Λ ≤ 8` at `p = 8` (leaving only `(01)^4` there).
4. **Pure-Kernel Verification of Base-10 `p = 11, 12` Outer Witnesses, Strict-Tree Junction
   Elimination, & Positive Calibration Controls (`base10_p11_p12_outer_witnesses_verified`,
   `base10_p11_p12_junction_trees_verified`, `junctionTreeEndTrueFast10_no_long_walk`,
   `seal_1996_base4_cycle2_verified`, `duncan_base2_tworun_verified`,
   `as4_base2_fourrun_zerodrift_verified`)**:
   Constructs genuine `ValidOuterWalk`s for the 29-column `p = 11` (`Λ = 4`) and 53-column `p = 12`
   (`Λ = 3`, Shadow `as4` Catch #3) `OUTER_PROP` witnesses, proves via strict-tree exhaustion that
   **no** `ValidJunctionWalk` of length `≥ 5` (period 11) or `≥ 4` (period 12) starts with
   flag `true` at `junctionRootState 10 ov aBits 1` on the following rotated inputs,
   with the indicated first pair excluded. Period 11 uses `0x470/0x65c` and excludes `(9, 0)`.
   Period 12 uses `0x888` with `0xd4a, 0xad4, 0x4ad` and excludes `(9, 0), (9, 0), (0, 9)`
   respectively. It also verifies symbolic `p`-step segment-word closure (`symWordIter b p segs = shiftSegs segs Δ`,
   without validity or palindrome avoidance) for David Seal's (1996) Base-4 `CYCLE2` 1-run family (`p = 6, Δ = 3`),
   Duncan's Base-2 2-run family (`p = 4, Δ = 1`), and Shadow `as4`'s Base-2 2-growing-run family with fixed
   zero-drift inner-shield block (`p = 4, Δ = 1`).
5. **Master `1 ≤ p ≤ 15` All-Width No-Go (`base10_no_krun_template_le_15`)**:
   Combines all unconditional kernel proofs above — including unconditional pure-kernel
   `p = 11, 12` `d_buf = 1` junction-walk extraction (`extract_junction_walk_dbuf1`) and
   `p = 11` `d_buf = 2` center-slice soundness (`midSlice_revAddWord`, `stepCenterPhases_traj`,
   `extract_center_hit_dbuf2`) — with the four purely atomic finite-automaton
   reachability hypotheses of `HighStateAutomatonCerts10Spec` at `p ∈ {8, 11, 12, 14, 15}`.
   Lean does not prove these four. Outside Lean, the archived search `verify_predicates.c`
   decides the first three on Lean's own representatives (outer searches of 1 to 244,785 states)
   and the fourth from its one junction root, and finds that all hold. The other archived
   search, `carry_transducer.c`, uses the smallest integer masks as representatives, and its
   census does not by itself settle them. The master proof uses `outer_p11_unique`
   and `outer_p12_unique` to restrict outer hits to the inputs above. Only period 11
   uses the buffer-two center reduction and `p11_center_empty`.
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. Universal Outside-In Carry-Transducer Semantics (`CarryTransducer`) -/

theorem eqPhaseSlot_iff {x y : PhaseSlot} : eqPhaseSlot x y = true ↔ x = y := by
  unfold eqPhaseSlot
  rcases x with ⟨xa, xc, xp⟩
  rcases y with ⟨ya, yc, yp⟩
  simp [Bool.and_eq_true, Nat.beq_eq, and_assoc]

theorem eqPhaseSlotList_iff :
    ∀ {xs ys : List PhaseSlot}, eqPhaseSlotList xs ys = true ↔ xs = ys
  | [], [] => by simp [eqPhaseSlotList]
  | [], _ :: _ => by simp [eqPhaseSlotList]
  | _ :: _, [] => by simp [eqPhaseSlotList]
  | x :: xs, y :: ys => by
    simp [eqPhaseSlotList, Bool.and_eq_true, eqPhaseSlot_iff, eqPhaseSlotList_iff]

/-- Specification of a period-`p` outside-in column carry transducer in base `b` with shift buffer
length `dBuf` and overflow profile `ov : List Bool` (`ov.length = p`). -/
structure CarryTransducer where
  b : ℕ
  p : ℕ
  dBuf : ℕ
  ov : List Bool
  deriving DecidableEq, Repr

theorem ValidOuterWalk.append {b : ℕ} {ov : List Bool}
    {r1 : Bool} {s0 s1 s2 : TransducerState} {w1 w2 : List (ℕ × ℕ)}
    (h1 : ValidOuterWalk b ov r1 s0 w1 s1)
    (h2 : ValidOuterWalk b ov (if w1.isEmpty then r1 else false) s1 w2 s2) :
    ValidOuterWalk b ov r1 s0 (w1 ++ w2) s2 := by
  induction h1 with
  | nil isRoot st => simpa using h2
  | cons hstep _ ih =>
    exact .cons hstep (ih (by simpa using h2))

theorem ValidJunctionWalk.append {b : ℕ} {ov : List Bool} {u0 v0 : ℕ}
    {r1 : Bool} {s0 s1 s2 : TransducerState} {w1 w2 : List (ℕ × ℕ)}
    (h1 : ValidJunctionWalk b ov u0 v0 r1 s0 w1 s1)
    (h2 : ValidJunctionWalk b ov u0 v0 (if w1.isEmpty then r1 else false) s1 w2 s2) :
    ValidJunctionWalk b ov u0 v0 r1 s0 (w1 ++ w2) s2 := by
  induction h1 with
  | nil isRoot st => simpa using h2
  | cons hstep _ ih =>
    exact .cons hstep (ih (by simpa using h2))

/-! ## 2. Fast Pure-Kernel Strict-Tree Exhaustion Checkers & Soundness Proofs -/

/-- Exact property of `stepPhasesList`: when the last element of `ov` is `true`, the final high
digit `outPair.1` of EVERY output `(outPair, _) ∈ stepPhasesList b ov phs hi lo` equals the last
slot's `pBuf`! -/
theorem stepPhasesList_last_true_hi (b : ℕ) :
    ∀ (ovs : List Bool) (phs : List PhaseSlot) (phLast : PhaseSlot) (hi lo : ℕ)
      (outPair : ℕ × ℕ) (nextPhs : List PhaseSlot),
      ovs.length = phs.length →
      (outPair, nextPhs) ∈ stepPhasesList b (ovs ++ [true]) (phs ++ [phLast]) hi lo →
      outPair.1 = phLast.pBuf
  | [], [], phLast, hi, lo, outPair, nextPhs, _, hmem => by
    simp only [List.nil_append, stepPhasesList, List.mem_append] at hmem
    rcases hmem with h0 | h1
    · by_cases hc : ((hi + lo + 0) / b == phLast.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map, List.mem_singleton] at h0
        rcases h0 with ⟨_, rfl, heq⟩
        exact (congrArg Prod.fst (Prod.mk.inj heq).1).symm
      · rw [Bool.eq_false_iff.mpr hc] at h0
        simp at h0
    · by_cases hc : ((hi + lo + 1) / b == phLast.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map, List.mem_singleton] at h1
        rcases h1 with ⟨_, rfl, heq⟩
        exact (congrArg Prod.fst (Prod.mk.inj heq).1).symm
      · rw [Bool.eq_false_iff.mpr hc] at h1
        simp at h1
  | o :: ovs, ph :: phs, phLast, hi, lo, outPair, nextPhs, hlen, hmem => by
    have hlen' : ovs.length = phs.length := by simpa using hlen
    simp only [List.cons_append, stepPhasesList, List.mem_append] at hmem
    rcases hmem with h0 | h1
    · by_cases hc : ((hi + lo + 0) / b == ph.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map] at h0
        rcases h0 with ⟨⟨op, rp⟩, hm, heq⟩
        have hpair : op = outPair := (Prod.mk.inj heq).1
        rw [← hpair]
        exact stepPhasesList_last_true_hi b ovs phs phLast _ _ op rp hlen' hm
      · rw [Bool.eq_false_iff.mpr hc] at h0
        simp at h0
    · by_cases hc : ((hi + lo + 1) / b == ph.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map] at h1
        rcases h1 with ⟨⟨op, rp⟩, hm, heq⟩
        have hpair : op = outPair := (Prod.mk.inj heq).1
        rw [← hpair]
        exact stepPhasesList_last_true_hi b ovs phs phLast _ _ op rp hlen' hm
      · rw [Bool.eq_false_iff.mpr hc] at h1
        simp at h1

theorem stepPhasesList_length (b : ℕ) :
    ∀ (ov : List Bool) (phs : List PhaseSlot) (hi lo : ℕ)
      (outPair : ℕ × ℕ) (nextPhs : List PhaseSlot),
      (outPair, nextPhs) ∈ stepPhasesList b ov phs hi lo →
      nextPhs.length = phs.length ∧ ov.length = phs.length
  | [], [], _, _, _, nextPhs, hmem => by
    simp only [stepPhasesList, List.mem_singleton] at hmem
    rcases Prod.mk.inj hmem with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, _, hmem => by simp [stepPhasesList] at hmem
  | _ :: _, [], _, _, _, _, hmem => by simp [stepPhasesList] at hmem
  | o :: ovs, ph :: phs, hi, lo, outPair, nextPhs, hmem => by
    simp only [stepPhasesList, List.mem_append] at hmem
    rcases hmem with h0 | h1
    · by_cases hc : ((hi + lo + 0) / b == ph.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map] at h0
        rcases h0 with ⟨⟨op, rp⟩, hm, heq⟩
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        have ih := stepPhasesList_length b ovs phs _ _ op rp hm
        simp [ih.1, ih.2]
      · rw [Bool.eq_false_iff.mpr hc] at h0
        simp at h0
    · by_cases hc : ((hi + lo + 1) / b == ph.c) = true
      · simp only [hc, ↓reduceIte, List.mem_map] at h1
        rcases h1 with ⟨⟨op, rp⟩, hm, heq⟩
        rcases Prod.mk.inj heq with ⟨_, rfl⟩
        have ih := stepPhasesList_length b ovs phs _ _ op rp hm
        simp [ih.1, ih.2]
      · rw [Bool.eq_false_iff.mpr hc] at h1
        simp at h1

/-- Constant-depth `O(1)` quotient/remainder by `10` on `0..19` with exact fallback for all `n`. -/
def divMod10Match : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3) | 4 => (0, 4)
  | 5 => (0, 5) | 6 => (0, 6) | 7 => (0, 7) | 8 => (0, 8) | 9 => (0, 9)
  | 10 => (1, 0) | 11 => (1, 1) | 12 => (1, 2) | 13 => (1, 3) | 14 => (1, 4)
  | 15 => (1, 5) | 16 => (1, 6) | 17 => (1, 7) | 18 => (1, 8) | 19 => (1, 9)
  | n => (n / 10, n % 10)

theorem divMod10Match_eq (n : ℕ) : divMod10Match n = (n / 10, n % 10) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | _ + 20 => rfl

/-- Depth-3 balanced universal quantifier over `0..9` avoiding `List.range 10` allocation. -/
def allFin10 (f : ℕ → Bool) : Bool :=
  ((f 0 && f 1) && (f 2 && f 3) && (f 4)) &&
  ((f 5 && f 6) && (f 7 && f 8) && (f 9))

theorem allFin10_iff (f : ℕ → Bool) :
    allFin10 f = true ↔ ∀ x < 10, f x = true := by
  unfold allFin10
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, h4⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩, h9⟩ x hx
    interval_cases x <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩, ⟨h 2 (by decide), h 3 (by decide)⟩⟩,
      h 4 (by decide)⟩,
      ⟨⟨h 5 (by decide), h 6 (by decide)⟩, ⟨h 7 (by decide), h 8 (by decide)⟩⟩,
      h 9 (by decide)⟩

/-- Base-10 phase stepper filtering `(hi_p, lo_p) == (tgtHi, tgtLo)` directly at the leaf so all
`p` stack frames pop before recursing to the next column depth. -/
def matchPhases10 (tgtHi tgtLo : ℕ) :
    List Bool → List PhaseSlot → ℕ → ℕ → List (List PhaseSlot)
  | [], [], hi, lo =>
    if Nat.beq hi tgtHi && Nat.beq lo tgtLo then [[]] else []
  | ov_t :: ovs, ph :: phs, hi, lo =>
    let s := hi + lo
    let (aNext, loOut) := divMod10Match (s + ph.a)
    let stepC (cIn : ℕ) : List (List PhaseSlot) :=
      let (cOut, hiOut) := divMod10Match (s + cIn)
      if Nat.beq cOut ph.c then
        let np := if ov_t then hiOut else 0
        let nextHi := if ov_t then ph.pBuf else hiOut
        (matchPhases10 tgtHi tgtLo ovs phs nextHi loOut).map (⟨aNext, cIn, np⟩ :: ·)
      else []
    stepC 0 ++ stepC 1
  | _, _, _, _ => []

theorem mem_matchPhases10_iff (tgtHi tgtLo : ℕ) :
    ∀ (ov : List Bool) (phs : List PhaseSlot) (hi lo : ℕ) (nextPhs : List PhaseSlot),
      nextPhs ∈ matchPhases10 tgtHi tgtLo ov phs hi lo ↔
        ((tgtHi, tgtLo), nextPhs) ∈ stepPhasesList 10 ov phs hi lo
  | [], [], hi, lo, nextPhs => by
    simp only [matchPhases10, stepPhasesList, List.mem_singleton, Prod.mk.injEq]
    by_cases h : (Nat.beq hi tgtHi && Nat.beq lo tgtLo) = true
    · simp only [h, ↓reduceIte, List.mem_singleton]
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨⟨rfl, rfl⟩, rfl⟩
      simp [Nat.beq_refl] at h
  | [], _ :: _, _, _, _ => by simp [matchPhases10, stepPhasesList]
  | _ :: _, [], _, _, _ => by simp [matchPhases10, stepPhasesList]
  | ov_t :: ovs, ph :: phs, hi, lo, nextPhs => by
    simp only [matchPhases10, stepPhasesList, divMod10Match_eq, List.mem_append]
    have hbeq : ∀ x y : ℕ, Nat.beq x y = (x == y) := fun _ _ => rfl
    simp only [hbeq]
    constructor
    · rintro (h0 | h1)
      · left
        by_cases hc : ((hi + lo + 0) / 10 == ph.c) = true
        · simp only [hc, ↓reduceIte, List.mem_map] at h0 ⊢
          rcases h0 with ⟨rp, hmem, rfl⟩
          exact ⟨((tgtHi, tgtLo), rp),
            (mem_matchPhases10_iff tgtHi tgtLo ovs phs _ _ rp).mp hmem, rfl⟩
        · rw [Bool.eq_false_iff.mpr hc] at h0; simp at h0
      · right
        by_cases hc : ((hi + lo + 1) / 10 == ph.c) = true
        · simp only [hc, ↓reduceIte, List.mem_map] at h1 ⊢
          rcases h1 with ⟨rp, hmem, rfl⟩
          exact ⟨((tgtHi, tgtLo), rp),
            (mem_matchPhases10_iff tgtHi tgtLo ovs phs _ _ rp).mp hmem, rfl⟩
        · rw [Bool.eq_false_iff.mpr hc] at h1; simp at h1
    · rintro (h0 | h1)
      · left
        by_cases hc : ((hi + lo + 0) / 10 == ph.c) = true
        · simp only [hc, ↓reduceIte, List.mem_map] at h0 ⊢
          rcases h0 with ⟨⟨op, rp⟩, hmem, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨rp, (mem_matchPhases10_iff tgtHi tgtLo ovs phs _ _ rp).mpr hmem, rfl⟩
        · rw [Bool.eq_false_iff.mpr hc] at h0; simp at h0
      · right
        by_cases hc : ((hi + lo + 1) / 10 == ph.c) = true
        · simp only [hc, ↓reduceIte, List.mem_map] at h1 ⊢
          rcases h1 with ⟨⟨op, rp⟩, hmem, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨rp, (mem_matchPhases10_iff tgtHi tgtLo ovs phs _ _ rp).mpr hmem, rfl⟩
        · rw [Bool.eq_false_iff.mpr hc] at h1; simp at h1

/-- Precomputed Base-10 `OUTER_SYM` target phase-slot vectors (computed once per necklace `ov`). -/
def symTgts10 (ov : List Bool) : List (List PhaseSlot) :=
  (List.range 10).filterMap fun d0 =>
    match outerSymTarget 10 ov d0 with
    | none => none
    | some tgt => some tgt.phases

theorem symTgts10_any_eq (ov : List Bool) (phs : List PhaseSlot) :
    ((symTgts10 ov).any fun tgt => eqPhaseSlotList tgt phs) =
      isOuterSymHit 10 ov ⟨phs, []⟩ := by
  unfold symTgts10 isOuterSymHit
  simp only [List.isEmpty_nil, Bool.true_and]
  induction (List.range 10) with
  | nil => rfl
  | cons d0 ds ih =>
    simp only [List.filterMap_cons, List.any_cons]
    cases outerSymTarget 10 ov d0 with
    | none => simpa using ih
    | some tgt => simp only [List.any_cons, ih]

/-- Fast depth-bounded strict-tree checker for Base-10 `OuterAutomaton` when `ov` ends in `true`,
supporting an optional cut-point list `skips` of already-verified subtree roots! -/
def outerTreeSkipList10 (ov : List Bool) (symTgts : List (List PhaseSlot))
    (skips : List (List PhaseSlot)) : ℕ → Bool → List PhaseSlot → Bool
  | 0, _, _ => false
  | fuel + 1, isRoot, phs =>
    if !isRoot && skips.any (fun sk => eqPhaseSlotList phs sk) then true
    else
      (if isRoot then true
       else !(isOuterPropHit 10 ov phs || symTgts.any (fun tgt => eqPhaseSlotList tgt phs))) &&
      match phs.getLast? with
      | none => true
      | some phLast =>
        let hi0 := phLast.pBuf
        if (if isRoot then decide (1 ≤ hi0) else true) && decide (hi0 < 10) then
          allFin10 fun lo0 =>
            (matchPhases10 hi0 lo0 ov phs hi0 lo0).all fun nextPhs =>
              outerTreeSkipList10 ov symTgts skips fuel false nextPhs
        else true

/-- **Soundness of `outerTreeSkipList10`**: if every cut-point `sk ∈ skips` is verified to have
no `ValidOuterWalk` reaching `isOuterAnyHit 10`, and `outerTreeSkipList10` returns `true` at `phs`,
then NO non-empty `ValidOuterWalk` from `⟨phs, []⟩` (or empty walk when `isRoot = false`) reaches
any `PROP` or `SYM` target! -/
theorem outerTreeSkipList10_sound {ovPre : List Bool} {skips : List (List PhaseSlot)}
    (hSkips : ∀ sk ∈ skips, ∀ cols stEnd,
      ValidOuterWalk 10 (ovPre ++ [true]) false ⟨sk, []⟩ cols stEnd →
      isOuterAnyHit 10 (ovPre ++ [true]) stEnd = false) :
    ∀ (fuel : ℕ) {isRoot : Bool} {phs : List PhaseSlot} {stEnd : TransducerState}
      {cols : List (ℕ × ℕ)},
      phs.length = (ovPre ++ [true]).length →
      outerTreeSkipList10 (ovPre ++ [true]) (symTgts10 (ovPre ++ [true])) skips fuel isRoot phs =
        true →
      ValidOuterWalk 10 (ovPre ++ [true]) isRoot ⟨phs, []⟩ cols stEnd →
      (isRoot = false ∨ cols ≠ []) →
      isOuterAnyHit 10 (ovPre ++ [true]) stEnd = false
  | 0, _, _, _, _, _, hchk, _, _ => by simp [outerTreeSkipList10] at hchk
  | fuel + 1, isRoot, phs, stEnd, cols, hlen, hchk, hwalk, hnonroot => by
    simp only [outerTreeSkipList10] at hchk
    by_cases hsk : (!isRoot && skips.any (fun sk => eqPhaseSlotList phs sk)) = true
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hsk
      rcases hsk with ⟨rfl, sk, hsk_mem, hsk_eq⟩
      rw [eqPhaseSlotList_iff.mp hsk_eq] at hwalk
      exact hSkips sk hsk_mem cols stEnd hwalk
    · rw [Bool.eq_false_iff.mpr hsk] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      rcases (Bool.and_eq_true _ _).mp hchk with ⟨hhit_here, hchildren⟩
      cases hwalk with
      | nil =>
        rcases hnonroot with rfl | hne
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', symTgts10_any_eq]
            at hhit_here
          exact hhit_here
        · exact (hne rfl).elim
      | @cons _ _ st1 _ col rest hstep hrest =>
        have hne_phs : phs ≠ [] := by
          intro hnil; rw [hnil] at hlen; simp at hlen
        have hlast_sp : phs = phs.dropLast ++ [phs.getLast hne_phs] :=
          (List.dropLast_append_getLast hne_phs).symm
        have hgetLast? : phs.getLast? = some (phs.getLast hne_phs) :=
          List.getLast?_eq_some_getLast hne_phs
        rw [hgetLast?] at hchildren
        dsimp only at hchildren
        unfold outerStep at hstep
        by_cases hcond : ((if isRoot then decide (1 ≤ col.1) else true) && decide (col.1 < 10) &&
            decide (col.2 < 10)) = true
        · rw [hcond] at hstep
          simp only [↓reduceIte, List.mem_filterMap] at hstep
          rcases hstep with ⟨⟨outPair, nextPhs⟩, hmem_ph, hmatch⟩
          by_cases hm_eq : (outPair.1 == col.1 && outPair.2 == col.2) = true
          · rw [hm_eq] at hmatch
            simp only [↓reduceIte, Option.some.injEq] at hmatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hm_eq
            have hhi_eq : outPair.1 = (phs.getLast hne_phs).pBuf := by
              rw [hlast_sp] at hmem_ph
              exact stepPhasesList_last_true_hi 10 ovPre phs.dropLast
                (phs.getLast hne_phs) col.1 col.2 outPair nextPhs (by simp [hlen]) hmem_ph
            have hcol1_eq : col.1 = (phs.getLast hne_phs).pBuf := hm_eq.1.symm.trans hhi_eq
            have hcond_split := (Bool.and_eq_true _ _).mp hcond
            have hcond_hi : ((if isRoot then decide (1 ≤ (phs.getLast hne_phs).pBuf) else true) &&
                decide ((phs.getLast hne_phs).pBuf < 10)) = true := by
              rw [← hcol1_eq]
              exact hcond_split.1
            rw [hcond_hi] at hchildren
            simp only [↓reduceIte] at hchildren
            have hlo_ok := (allFin10_iff _).mp hchildren col.2 (of_decide_eq_true hcond_split.2)
            have hm_match : nextPhs ∈
                matchPhases10 (phs.getLast hne_phs).pBuf col.2 (ovPre ++ [true]) phs
                  (phs.getLast hne_phs).pBuf col.2 := by
              rw [mem_matchPhases10_iff, ← hcol1_eq]
              have hop : outPair = (col.1, col.2) := Prod.ext hm_eq.1 hm_eq.2
              rwa [← hop]
            have hnst_ok := List.all_eq_true.mp hlo_ok nextPhs hm_match
            have hlen1 : nextPhs.length = (ovPre ++ [true]).length :=
              (stepPhasesList_length 10 (ovPre ++ [true]) phs col.1 col.2
                outPair nextPhs hmem_ph).1.trans hlen
            rw [← hmatch] at hrest
            exact outerTreeSkipList10_sound hSkips fuel hlen1 hnst_ok hrest (Or.inl rfl)
          · rw [Bool.eq_false_iff.mpr hm_eq] at hmatch; simp at hmatch
        · rw [Bool.eq_false_iff.mpr hcond] at hstep; simp at hstep

/-- Fast depth-bounded strict-tree exhaustion checker for Base-10 `JunctionAutomaton` when `ov`
ends in `true`: exploits `outPair.1 = phLast.pBuf` (`stepPhasesList_last_true_hi`) to prune `90%`
of leaf nodes in `O(1)`! -/
def junctionTreeEndTrueFast10 (ov : List Bool) (u0 v0 : ℕ) :
    ℕ → Bool → List PhaseSlot → List (ℕ × ℕ) → Bool
  | 0, _, _, _ => false
  | fuel + 1, isRoot, phs, fifo =>
    match phs.getLast? with
    | none => true
    | some phLast =>
      match fifo with
      | [] =>
        let hi0 := phLast.pBuf
        if decide (hi0 < 10) then
          allFin10 fun lo0 =>
            if isRoot && Nat.beq hi0 u0 && Nat.beq lo0 v0 then true
            else
              (matchPhases10 hi0 lo0 ov phs hi0 lo0).all fun nextPhs =>
                junctionTreeEndTrueFast10 ov u0 v0 fuel false nextPhs []
        else true
      | oldest :: restFifo =>
        if Nat.beq phLast.pBuf oldest.1 then
          allFin10 fun hi0 =>
            allFin10 fun lo0 =>
              if isRoot && Nat.beq hi0 u0 && Nat.beq lo0 v0 then true
              else
                (matchPhases10 oldest.1 oldest.2 ov phs hi0 lo0).all fun nextPhs =>
                  junctionTreeEndTrueFast10 ov u0 v0 fuel false nextPhs (restFifo ++ [(hi0, lo0)])
        else true

/-- **Soundness of `junctionTreeEndTrueFast10`**: if `junctionTreeEndTrueFast10` returns `true` at
`fuel`, then NO `ValidJunctionWalk` of length `≥ fuel` exists from `⟨phs, fifo⟩`! -/
theorem junctionTreeEndTrueFast10_no_long_walk {ovPre : List Bool} {u0 v0 : ℕ} :
    ∀ (fuel : ℕ) {isRoot : Bool} {phs : List PhaseSlot} {fifo cols : List (ℕ × ℕ)}
      {stEnd : TransducerState},
      phs.length = (ovPre ++ [true]).length →
      junctionTreeEndTrueFast10 (ovPre ++ [true]) u0 v0 fuel isRoot phs fifo = true →
      ValidJunctionWalk 10 (ovPre ++ [true]) u0 v0 isRoot ⟨phs, fifo⟩ cols stEnd →
      cols.length < fuel
  | 0, _, _, _, _, _, _, hchk, _ => by simp [junctionTreeEndTrueFast10] at hchk
  | fuel + 1, isRoot, phs, fifo, cols, stEnd, hlen, hchk, hwalk => by
    cases hwalk with
    | nil => simp
    | @cons _ _ st1 _ col rest hstep hrest =>
      have hne_phs : phs ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen
      have hlast_sp : phs = phs.dropLast ++ [phs.getLast hne_phs] :=
        (List.dropLast_append_getLast hne_phs).symm
      have hgetLast? : phs.getLast? = some (phs.getLast hne_phs) :=
        List.getLast?_eq_some_getLast hne_phs
      simp only [junctionTreeEndTrueFast10, hgetLast?] at hchk
      unfold junctionStep at hstep
      by_cases hc : (decide (col.1 < 10) && decide (col.2 < 10) &&
          !(isRoot && (col.1 == u0) && (col.2 == v0))) = true
      · rw [hc] at hstep
        simp only [↓reduceIte] at hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        have hnot_skip : (isRoot && Nat.beq col.1 u0 && Nat.beq col.2 v0) = false := by
          have hbeq : ∀ x y : ℕ, Nat.beq x y = (x == y) := fun _ _ => rfl
          simpa only [hbeq, Bool.not_eq_true'] using hc.2
        cases fifo with
        | nil =>
          simp only [List.mem_filterMap] at hstep
          rcases hstep with ⟨⟨outPair, nextPhs⟩, hmem_ph, hmatch⟩
          by_cases hm_eq : (outPair.1 == col.1 && outPair.2 == col.2) = true
          · rw [hm_eq] at hmatch
            simp only [↓reduceIte, Option.some.injEq] at hmatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hm_eq
            have hhi_eq : outPair.1 = (phs.getLast hne_phs).pBuf := by
              rw [hlast_sp] at hmem_ph
              exact stepPhasesList_last_true_hi 10 ovPre phs.dropLast
                (phs.getLast hne_phs) col.1 col.2 outPair nextPhs (by simp [hlen]) hmem_ph
            have hcol1_eq : col.1 = (phs.getLast hne_phs).pBuf := hm_eq.1.symm.trans hhi_eq
            have hhi_lt : decide ((phs.getLast hne_phs).pBuf < 10) = true := by
              rw [← hcol1_eq]; exact decide_eq_true hc.1.1
            simp only [hhi_lt, ↓reduceIte] at hchk
            have hlo_ok := (allFin10_iff _).mp hchk col.2 hc.1.2
            rw [← hcol1_eq] at hlo_ok
            simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at hlo_ok
            have hm_match : nextPhs ∈
                matchPhases10 col.1 col.2 (ovPre ++ [true]) phs col.1 col.2 := by
              rw [mem_matchPhases10_iff]
              have hop : outPair = (col.1, col.2) := Prod.ext hm_eq.1 hm_eq.2
              rwa [← hop]
            have hnst_ok := List.all_eq_true.mp hlo_ok nextPhs hm_match
            have hlen1 : nextPhs.length = (ovPre ++ [true]).length :=
              (stepPhasesList_length 10 (ovPre ++ [true]) phs col.1 col.2
                outPair nextPhs hmem_ph).1.trans hlen
            rw [← hmatch] at hrest
            have ih := junctionTreeEndTrueFast10_no_long_walk fuel hlen1 hnst_ok hrest
            simp only [List.length_cons]; omega
          · rw [Bool.eq_false_iff.mpr hm_eq] at hmatch; simp at hmatch
        | cons oldest restFifo =>
          simp only [List.mem_filterMap] at hstep
          rcases hstep with ⟨⟨outPair, nextPhs⟩, hmem_ph, hmatch⟩
          by_cases hm_eq : (outPair.1 == oldest.1 && outPair.2 == oldest.2) = true
          · rw [hm_eq] at hmatch
            simp only [↓reduceIte, Option.some.injEq] at hmatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hm_eq
            have hhi_eq : outPair.1 = (phs.getLast hne_phs).pBuf := by
              rw [hlast_sp] at hmem_ph
              exact stepPhasesList_last_true_hi 10 ovPre phs.dropLast
                (phs.getLast hne_phs) col.1 col.2 outPair nextPhs (by simp [hlen]) hmem_ph
            have hpb_eq : Nat.beq (phs.getLast hne_phs).pBuf oldest.1 = true :=
              Nat.beq_eq.mpr (hhi_eq.symm.trans hm_eq.1)
            simp only [hpb_eq, ↓reduceIte] at hchk
            have h1 := (allFin10_iff _).mp hchk col.1 hc.1.1
            have h2 := (allFin10_iff _).mp h1 col.2 hc.1.2
            simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at h2
            have hm_match : nextPhs ∈
                matchPhases10 oldest.1 oldest.2 (ovPre ++ [true]) phs col.1 col.2 := by
              rw [mem_matchPhases10_iff]
              have hop : outPair = (oldest.1, oldest.2) := Prod.ext hm_eq.1 hm_eq.2
              rwa [← hop]
            have hnst_ok := List.all_eq_true.mp h2 nextPhs hm_match
            have hlen1 : nextPhs.length = (ovPre ++ [true]).length :=
              (stepPhasesList_length 10 (ovPre ++ [true]) phs col.1 col.2
                outPair nextPhs hmem_ph).1.trans hlen
            rw [← hmatch] at hrest
            have ih := junctionTreeEndTrueFast10_no_long_walk fuel hlen1 hnst_ok hrest
            simp only [List.length_cons]; omega
          · rw [Bool.eq_false_iff.mpr hm_eq] at hmatch; simp at hmatch
      · rw [Bool.eq_false_iff.mpr hc] at hstep; simp at hstep

/-! ## 3. Universal Carry-Budget Theorem (`base10_two_lambda_le_period`, ALL `p ≥ 1`) -/

/-- Closed-form potential on column-0 digit pairs `(hi, lo) ∈ {1..9} × {0..9}` in Base 10. -/
def col0Pot10 (hi lo : ℕ) : ℤ :=
  if hi == 1 then
    if lo == 0 then 0
    else if lo == 1 || lo == 9 then 1
    else 2
  else if hi == 2 then
    if lo == 1 then 1 else if lo == 2 then 2 else 3
  else if hi == 3 then
    if lo == 2 || lo == 3 then 2 else 3
  else if hi == 4 && lo == 3 then 2
  else 3

def checkCol0Pot10Step : Bool :=
  (List.range 9).all fun hIdx =>
    let hi := hIdx + 1
    (List.range 10).all fun lo =>
      ([0, 1] : List ℕ).all fun ov =>
        ([0, 1] : List ℕ).all fun cIn =>
          if (hi + lo + cIn) / 10 == ov then
            let hi' := if ov == 1 then 1 else (hi + lo + cIn) % 10
            let lo' := (hi + lo) % 10
            if 1 ≤ hi' then
              decide (col0Pot10 hi' lo' - col0Pot10 hi lo ≤ 1 - 2 * (ov : ℤ))
            else true
          else true

theorem col0Pot10_step_verified : checkCol0Pot10Step = true := by
  decide

theorem col0Pot10_step_ineq {hi lo ov cIn : ℕ}
    (hhi_ge : 1 ≤ hi) (hhi_lt : hi < 10) (hlo_lt : lo < 10)
    (hov_le : ov ≤ 1) (hc_le : cIn ≤ 1)
    (hdiv : (hi + lo + cIn) / 10 = ov) :
    let hi' := if ov = 1 then 1 else (hi + lo + cIn) % 10
    let lo' := (hi + lo) % 10
    1 ≤ hi' → col0Pot10 hi' lo' - col0Pot10 hi lo ≤ 1 - 2 * (ov : ℤ) := by
  intro hi' lo' hhi'_ge
  have hchk := col0Pot10_step_verified
  unfold checkCol0Pot10Step at hchk
  have h1 := List.all_eq_true.mp hchk (hi - 1) (List.mem_range.mpr (by omega))
  have hsub : hi - 1 + 1 = hi := by omega
  dsimp only at h1
  rw [hsub] at h1
  have h2 := List.all_eq_true.mp h1 lo (List.mem_range.mpr hlo_lt)
  have hov_mem : ov ∈ ([0, 1] : List ℕ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with rfl | rfl <;> simp
  have hc_mem : cIn ∈ ([0, 1] : List ℕ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le with rfl | rfl <;> simp
  have h3 := List.all_eq_true.mp h2 ov hov_mem
  have h4 := List.all_eq_true.mp h3 cIn hc_mem
  have hdiv_b : ((hi + lo + cIn) / 10 == ov) = true := beq_iff_eq.mpr hdiv
  simp only [hdiv_b, ↓reduceIte] at h4
  have hi'_eq : (if ov == 1 then 1 else (hi + lo + cIn) % 10) = hi' := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with rfl | rfl <;> rfl
  rw [hi'_eq] at h4
  simp only [hhi'_ge, ↓reduceIte, decide_eq_true_eq] at h4
  exact h4

/-- **All-Period Base-10 Carry-Budget Theorem (`base10_two_lambda_le_period`) — 100% UNCONDITIONAL**:
For **EVERY** valid closed Base-10 `k`-run (`k ≥ 1`) periodic template `T` of **ANY** period `p ≥ 1`
(arbitrary positive slopes, arbitrary `Δ ≥ 1`, arbitrary finite block widths),
`2 * (∑_{t=0}^{p-1} λ_t) ≤ p` and `2 * (∑_{j=1}^k c_j) * Δ ≤ p`! -/
theorem base10_two_lambda_le_period {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ) :
    2 * (∑ t ∈ Finset.range p, T.overflowBit t) ≤ p ∧
    2 * (∑ j : Fin T.k, T.slope j) * Δ ≤ p := by
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hglob := global_growth_identity hV hCl
  rcases hglob.2.2.2 with ⟨M_ov, hM_ov⟩
  let Wmax := max (wordThresh T.canonSegs) (wordThresh T.canonSegs.reverse)
  let m := max T.m0 (max M_ov (max (wordThresh T.toRawSegs) (Wmax + 4)))
  have hm0 : T.m0 ≤ m := le_max_left _ _
  have hm_ov : M_ov ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_raw : wordThresh T.toRawSegs ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm_big : Wmax + 4 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let Wseq := fun t => (revAddWord 10)^[t] (T.evalWord m)
  have hval_m : ValidMSB 10 (T.evalWord m) := by
    have hv := hV.2.2.2.2.2.2.1 m hm0
    rwa [hb10] at hv
  have hval_t : ∀ t, ValidMSB 10 (Wseq t) :=
    fun t => revAddWord_iterate_valid (by decide) hval_m t
  have hlen_pos : ∀ t, 1 ≤ (Wseq t).length := by
    intro t
    cases h : Wseq t with
    | nil => exact ((hval_t t).1 h).elim
    | cons _ _ => simp
  let hi := fun t => (Wseq t)[0]'(hlen_pos t)
  let lo := fun t => (Wseq t).reverse[0]'(by rw [List.length_reverse]; exact hlen_pos t)
  have hhead_ge : ∀ (ds : List ℕ), ValidMSB 10 ds → ∀ (h0 : 0 < ds.length), 1 ≤ ds[0]'h0 := by
    intro ds hv h0
    cases ds with
    | nil => simp at h0
    | cons a tl =>
      have ha0 : a ≠ 0 := fun hz => hv.2.2 (by simp [hz])
      simp only [List.getElem_cons_zero]
      omega
  have hhi_ge : ∀ t, 1 ≤ hi t := fun t => hhead_ge (Wseq t) (hval_t t) (hlen_pos t)
  have hstep_pot : ∀ t < p,
      col0Pot10 (hi (t + 1)) (lo (t + 1)) - col0Pot10 (hi t) (lo t) ≤
        1 - 2 * (T.overflowBit t : ℤ) := by
    intro t ht
    have hlaw := revAddWord_column_laws (b := 10) (by decide) (hval_t t) (d := 0) (hlen_pos t)
    have hov_eq : stepOverflow 10 (Wseq t) = T.overflowBit t := by
      have ho := hM_ov m hm_ov t ht
      simpa [hb10, Wseq] using ho
    have hov_le : T.overflowBit t ≤ 1 := hglob.1 t ht
    let cIn := msbCarry 10 (Wseq t) 1
    have hc_le : cIn ≤ 1 := msbCarry_le_one (by decide) (hval_t t) 1
    have hcOut : msbCarry 10 (Wseq t) 0 = (hi t + lo t + cIn) / 10 := hlaw.2.1
    rw [msbCarry_zero, hov_eq] at hcOut
    have hnext_eq : Wseq (t + 1) = revAddWord 10 (Wseq t) :=
      Function.iterate_succ_apply' (revAddWord 10) t (T.evalWord m)
    have hhi_lt : hi t < 10 := (hval_t t).2.1 _ (List.getElem_mem _)
    have hlo_lt : lo t < 10 := (hval_t t).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
    have hineq := col0Pot10_step_ineq (hhi_ge t) hhi_lt hlo_lt hov_le hc_le hcOut.symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
    · have hl0 := hlaw.2.2.1 (hov_eq.trans hov0)
      rcases hl0.2 with ⟨_, _, hhi1, hlo1⟩
      have hh : hi (t + 1) = (hi t + lo t + cIn) % 10 := by
        dsimp only [hi]
        exact (getElem_of_eq hnext_eq).trans hhi1
      have hl : lo (t + 1) = (hi t + lo t) % 10 := by
        dsimp only [lo]
        rw [carryAt_zero, Nat.add_zero] at hlo1
        exact (getElem_of_eq (congrArg List.reverse hnext_eq)).trans hlo1
      dsimp only at hineq
      simp only [hov0, zero_ne_one, ↓reduceIte] at hineq
      have hge1 : 1 ≤ (hi t + lo t + cIn) % 10 := hh ▸ hhi_ge (t + 1)
      have hres := hineq hge1
      rw [hh, hl, hov0]
      exact hres
    · have hl1 := hlaw.2.2.2 (hov_eq.trans hov1)
      rcases hl1.2.2 with ⟨_, _, _, hlo1⟩
      have hh : hi (t + 1) = 1 := by
        dsimp only [hi]
        rw [← getD_eq_getElem_of_lt _ _ (hlen_pos (t + 1)), hnext_eq]
        exact hl1.2.1
      have hl : lo (t + 1) = (hi t + lo t) % 10 := by
        dsimp only [lo]
        rw [carryAt_zero, Nat.add_zero] at hlo1
        exact (getElem_of_eq (congrArg List.reverse hnext_eq)).trans hlo1
      dsimp only at hineq
      simp only [hov1, ↓reduceIte] at hineq
      have hres := hineq (le_refl 1)
      rw [hh, hl, hov1]
      exact hres
  have hWp_eq : Wseq p = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB 10 (T.evalWord (m + Δ)) := by
      have hv := hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
      rwa [hb10] at hv
    apply ofDigitsMSB_inj (by decide) (hval_t p) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB (by decide) hval_m p]
    have hcl := hCl.2.2 m hm0
    simpa [hb10, KRunTemplate.evalNat] using hcl
  have hhi_close : hi p = hi 0 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs)
      (K := leadConstBound T.canonSegs) (R := 2)
      hcan0.1 hV.totalSlope_pos (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m)
      (by have : wordThresh T.canonSegs ≤ Wmax := le_max_left _ _; omega)
      (by have : wordThresh T.canonSegs ≤ Wmax := le_max_left _ _; omega)).1
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    have hget : ((T.evalWord (m + Δ)).take (leadConstBound T.canonSegs + 2))[0]'(by
        simp; have := hlen_pos p; rw [hWp_eq] at this; omega) =
      ((T.evalWord m).take (leadConstBound T.canonSegs + 2))[0]'(by
        simp; exact hlen_pos 0) := getElem_of_eq hstab
    simp only [List.getElem_take] at hget
    dsimp only [hi]
    exact (getElem_of_eq hWp_eq).trans hget
  have hlo_close : lo p = lo 0 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs.reverse)
      (K := leadConstBound T.canonSegs.reverse) (R := 2)
      (fun s hs => hcan0.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hV.totalSlope_pos) (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m)
      (by have : wordThresh T.canonSegs.reverse ≤ Wmax := le_max_right _ _; omega)
      (by have : wordThresh T.canonSegs.reverse ≤ Wmax := le_max_right _ _; omega)).1
    rw [← evalSegs_reverse, ← evalSegs_reverse] at hstab
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    have hget : ((T.evalWord (m + Δ)).reverse.take (leadConstBound T.canonSegs.reverse + 2))[0]'(by
        simp; have := hlen_pos p; rw [hWp_eq] at this; omega) =
      ((T.evalWord m).reverse.take (leadConstBound T.canonSegs.reverse + 2))[0]'(by
        simp; exact hlen_pos 0) := getElem_of_eq hstab
    simp only [List.getElem_take] at hget
    dsimp only [lo]
    exact (getElem_of_eq (congrArg List.reverse hWp_eq)).trans hget
  have htele : ∀ n ≤ p,
      col0Pot10 (hi n) (lo n) - col0Pot10 (hi 0) (lo 0) ≤
        (n : ℤ) - 2 * ∑ t ∈ Finset.range n, (T.overflowBit t : ℤ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      have ih' := ih (by omega)
      have hst := hstep_pot n (by omega)
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      linarith
  have hp_ineq := htele p (le_refl p)
  rw [hhi_close, hlo_close, sub_self] at hp_ineq
  have hsum_cast : (∑ t ∈ Finset.range p, (T.overflowBit t : ℤ)) =
      ((∑ t ∈ Finset.range p, T.overflowBit t : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
  rw [hsum_cast] at hp_ineq
  have h2le : 2 * (∑ t ∈ Finset.range p, T.overflowBit t) ≤ p := by omega
  refine ⟨h2le, ?_⟩
  rw [Nat.mul_assoc, ← hglob.2.1]
  exact h2le

/-- Immediate corollary: NO valid closed Base-10 `k`-run template (`k ≥ 1`) exists at period
`p = 1`! -/
theorem base10_no_krun_period_1 {T : KRunTemplate} {Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes 1 Δ) : False := by
  have hbud := (base10_two_lambda_le_period hV hb10 hCl).1
  have hglob := (global_growth_identity hV hCl).2.2.1
  have h1 : 1 ≤ T.k * Δ := Nat.mul_le_mul hV.2.1 hCl.2.1
  omega

/-! ## 4. Soundness of `OuterAutomaton` from `KRunTemplate` -/

/-- Helper building the transducer state along a concrete `ValidMSB b` trajectory `W_0, ..., W_p`
at column depth `d`. -/
def trajOuterState (b p : ℕ) (W : ℕ → List ℕ) (d : ℕ) : TransducerState :=
  ⟨(List.range p).map fun t =>
    let ov_t := stepOverflow b (W t) == 1
    ⟨carryAt b (W t).reverse (W t) 0 d,
     msbCarry b (W t) d,
     if ov_t then (W (t + 1)).getD d 0 else 0⟩,
   []⟩

theorem stepPhasesList_traj (b : ℕ) {W : ℕ → List ℕ} :
    ∀ (ts : List ℕ) (d : ℕ),
      (∀ t ∈ ts, ValidMSB b (W t) ∧ d + 2 ≤ (W t).length ∧ W (t + 1) = revAddWord b (W t)) →
      2 ≤ b →
      ∀ (t0 : ℕ) (hne : ts ≠ []),
        ts.head? = some t0 →
        (∀ (i : ℕ) (hi : i + 1 < ts.length), ts[i + 1]'hi = ts[i]'(Nat.lt_of_succ_lt hi) + 1) →
        let tLast := ts.getLast hne
        let ovs := ts.map (fun t => stepOverflow b (W t) == 1)
        let phsIn := ts.map fun t =>
          (⟨carryAt b (W t).reverse (W t) 0 d,
            msbCarry b (W t) d,
            if stepOverflow b (W t) == 1 then (W (t + 1)).getD d 0 else 0⟩ : PhaseSlot)
        let phsOut := ts.map fun t =>
          (⟨carryAt b (W t).reverse (W t) 0 (d + 1),
            msbCarry b (W t) (d + 1),
            if stepOverflow b (W t) == 1 then (W (t + 1)).getD (d + 1) 0 else 0⟩ : PhaseSlot)
        (((W (tLast + 1)).getD d 0, (W (tLast + 1)).reverse.getD d 0), phsOut) ∈
          stepPhasesList b ovs phsIn ((W t0).getD d 0) ((W t0).reverse.getD d 0)
  | [], _, _, _, _, hne, _, _ => (hne rfl).elim
  | [t], d, hW, hb, t0, _, hhead, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hWt := hW t (List.mem_singleton_self t)
    have hd_lt : d < (W t).length := by omega
    have hlaw := revAddWord_column_laws hb hWt.1 hd_lt
    have hget_hi : (W t).getD d 0 = (W t)[d]'hd_lt := getD_eq_getElem_of_lt _ _ hd_lt
    have hget_lo : (W t).reverse.getD d 0 = (W t).reverse[d]'(by simp [hd_lt]) :=
      getD_eq_getElem_of_lt _ _ (by simp [hd_lt])
    have hov_le : stepOverflow b (W t) ≤ 1 :=
      addLSBAux_carry_le (by omega) _ _ 0 List.length_reverse
        (fun x hx => hWt.1.2.1 x (List.mem_reverse.mp hx)) hWt.1.2.1 (by omega)
    have hcIn_le : msbCarry b (W t) (d + 1) ≤ 1 := msbCarry_le_one hb hWt.1 (d + 1)
    simp only [List.map_singleton, List.getLast_singleton, stepPhasesList]
    rw [hget_hi, hget_lo]
    have hc_div : (((W t)[d]'hd_lt + (W t).reverse[d]'(by simp [hd_lt]) +
        msbCarry b (W t) (d + 1)) / b == msbCarry b (W t) d) = true :=
      beq_iff_eq.mpr hlaw.2.1.symm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcIn_le with hc0 | hc1
    · rw [hc0] at hc_div ⊢
      simp only [List.mem_append]
      left
      simp only [hc_div, ↓reduceIte, List.mem_singleton]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · rcases (hlaw.2.2.1 hov0).2 with ⟨h1, h2, hh1, hl1⟩
        simp only [hov0, hWt.2.2]
        rw [getD_eq_getElem_of_lt _ _ h1, getD_eq_getElem_of_lt _ _ h2, hh1, hl1, ← hlaw.1]
        simp [hc0]
      · rcases (hlaw.2.2.2 hov1).2.2 with ⟨h1, h2, hh1, hl1⟩
        simp only [hov1, beq_self_eq_true, ↓reduceIte, hWt.2.2]
        rw [getD_eq_getElem_of_lt _ _ h1, getD_eq_getElem_of_lt _ _ h2, hh1, hl1, ← hlaw.1]
        simp [hc0]
    · rw [hc1] at hc_div ⊢
      simp only [List.mem_append]
      right
      simp only [hc_div, ↓reduceIte, List.mem_singleton]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · rcases (hlaw.2.2.1 hov0).2 with ⟨h1, h2, hh1, hl1⟩
        simp only [hov0, hWt.2.2]
        rw [getD_eq_getElem_of_lt _ _ h1, getD_eq_getElem_of_lt _ _ h2, hh1, hl1, ← hlaw.1]
        simp [hc1]
      · rcases (hlaw.2.2.2 hov1).2.2 with ⟨h1, h2, hh1, hl1⟩
        simp only [hov1, beq_self_eq_true, ↓reduceIte, hWt.2.2]
        rw [getD_eq_getElem_of_lt _ _ h1, getD_eq_getElem_of_lt _ _ h2, hh1, hl1, ← hlaw.1]
        simp [hc1]
  | t :: t1 :: rest, d, hW, hb, t0, _, hhead, hconsec => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have ht1_eq : t1 = t + 1 := hconsec 0 (by simp)
    subst ht1_eq
    have hWt := hW t (List.mem_cons_self ..)
    have hd_lt : d < (W t).length := by omega
    have hlaw := revAddWord_column_laws hb hWt.1 hd_lt
    have hov_le : stepOverflow b (W t) ≤ 1 :=
      addLSBAux_carry_le (by omega) _ _ 0 List.length_reverse
        (fun x hx => hWt.1.2.1 x (List.mem_reverse.mp hx)) hWt.1.2.1 (by omega)
    have hcIn_le : msbCarry b (W t) (d + 1) ≤ 1 := msbCarry_le_one hb hWt.1 (d + 1)
    have ih := stepPhasesList_traj b ((t + 1) :: rest) d
      (fun q hq => hW q (List.mem_cons_of_mem t hq)) hb (t + 1) (by simp) rfl
      (fun i hi => hconsec (i + 1) (by simpa using hi))
    let hi := (W t)[d]'hd_lt
    let lo := (W t).reverse[d]'(by simp [hd_lt])
    let o_t : Bool := stepOverflow b (W t) == 1
    let phIn_t : PhaseSlot :=
      ⟨carryAt b (W t).reverse (W t) 0 d,
       msbCarry b (W t) d,
       if stepOverflow b (W t) == 1 then (W (t + 1)).getD d 0 else 0⟩
    let phOut_t : PhaseSlot :=
      ⟨carryAt b (W t).reverse (W t) 0 (d + 1),
       msbCarry b (W t) (d + 1),
       if stepOverflow b (W t) == 1 then (W (t + 1)).getD (d + 1) 0 else 0⟩
    let ovsRest := ((t + 1) :: rest).map (fun q => stepOverflow b (W q) == 1)
    let phsInRest := ((t + 1) :: rest).map fun q =>
      (⟨carryAt b (W q).reverse (W q) 0 d,
        msbCarry b (W q) d,
        if stepOverflow b (W q) == 1 then (W (q + 1)).getD d 0 else 0⟩ : PhaseSlot)
    let phsOutRest := ((t + 1) :: rest).map fun q =>
      (⟨carryAt b (W q).reverse (W q) 0 (d + 1),
        msbCarry b (W q) (d + 1),
        if stepOverflow b (W q) == 1 then (W (q + 1)).getD (d + 1) 0 else 0⟩ : PhaseSlot)
    let outPair := ((W (((t + 1) :: rest).getLast (List.cons_ne_nil _ _) + 1)).getD d 0,
                    (W (((t + 1) :: rest).getLast (List.cons_ne_nil _ _) + 1)).reverse.getD d 0)
    have hget_hi : (W t).getD d 0 = hi := getD_eq_getElem_of_lt _ _ hd_lt
    have hget_lo : (W t).reverse.getD d 0 = lo := getD_eq_getElem_of_lt _ _ (by simp [hd_lt])
    have hc_div : ∀ c, c = msbCarry b (W t) (d + 1) → ((hi + lo + c) / b == phIn_t.c) = true := by
      intro c hc_eq; dsimp only [hi, lo, phIn_t]; rw [hc_eq]; exact beq_iff_eq.mpr hlaw.2.1.symm
    have hnextHi : ∀ c, c = msbCarry b (W t) (d + 1) →
        (if o_t then phIn_t.pBuf else (hi + lo + c) % b) = (W (t + 1)).getD d 0 := by
      intro c hc_eq
      change (if stepOverflow b (W t) == 1 then
          if stepOverflow b (W t) == 1 then (W (t + 1)).getD d 0 else 0
        else (hi + lo + c) % b) = (W (t + 1)).getD d 0
      rw [hc_eq]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · have hbf : (stepOverflow b (W t) == 1) = false := by simp [hov0]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rcases (hlaw.2.2.1 hov0).2 with ⟨h1, _, hh1, _⟩
        rw [hWt.2.2, getD_eq_getElem_of_lt _ _ h1, hh1]
      · have hbt : (stepOverflow b (W t) == 1) = true := by simp [hov1]
        simp only [hbt, ↓reduceIte]
    have hlo_nxt : (hi + lo + phIn_t.a) % b = (W (t + 1)).reverse.getD d 0 := by
      dsimp only [hi, lo, phIn_t]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · rcases (hlaw.2.2.1 hov0).2 with ⟨_, h2, _, hl1⟩
        rw [hWt.2.2, getD_eq_getElem_of_lt _ _ h2, hl1]
      · rcases (hlaw.2.2.2 hov1).2.2 with ⟨_, h2, _, hl1⟩
        rw [hWt.2.2, getD_eq_getElem_of_lt _ _ h2, hl1]
    have hphOut : ∀ c, c = msbCarry b (W t) (d + 1) →
        (⟨(hi + lo + phIn_t.a) / b, c, if o_t then (hi + lo + c) % b else 0⟩ : PhaseSlot) = phOut_t := by
      intro c hc_eq
      change (⟨(hi + lo + carryAt b (W t).reverse (W t) 0 d) / b, c,
          if stepOverflow b (W t) == 1 then (hi + lo + c) % b else 0⟩ : PhaseSlot) =
        ⟨carryAt b (W t).reverse (W t) 0 (d + 1), msbCarry b (W t) (d + 1),
          if stepOverflow b (W t) == 1 then (W (t + 1)).getD (d + 1) 0 else 0⟩
      rw [hc_eq, ← hlaw.1]
      congr 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · have hbf : (stepOverflow b (W t) == 1) = false := by simp [hov0]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      · have hbt : (stepOverflow b (W t) == 1) = true := by simp [hov1]
        simp only [hbt, ↓reduceIte]
        rcases (hlaw.2.2.2 hov1).2.2 with ⟨h1, _, hh1, _⟩
        rw [hWt.2.2, getD_eq_getElem_of_lt _ _ h1, hh1]
    change (outPair, phOut_t :: phsOutRest) ∈
      stepPhasesList b (o_t :: ovsRest) (phIn_t :: phsInRest) ((W t).getD d 0) ((W t).reverse.getD d 0)
    rw [hget_hi, hget_lo]
    dsimp only [stepPhasesList]
    rw [List.mem_append]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcIn_le with hc0 | hc1
    · left
      simp only [hc_div 0 hc0.symm, ↓reduceIte, List.mem_map]
      rw [hnextHi 0 hc0.symm, hlo_nxt, hphOut 0 hc0.symm]
      exact ⟨(outPair, phsOutRest), ih, rfl⟩
    · right
      simp only [hc_div 1 hc1.symm, ↓reduceIte, List.mem_map]
      rw [hnextHi 1 hc1.symm, hlo_nxt, hphOut 1 hc1.symm]
      exact ⟨(outPair, phsOutRest), ih, rfl⟩

theorem rotateList_length {α : Type*} (xs : List α) (rot : ℕ) :
    (rotateList xs rot).length = xs.length := by
  unfold rotateList
  by_cases h0 : xs.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp
  · have hr : rot % xs.length < xs.length := Nat.mod_lt _ (by omega)
    simp; omega

private theorem getElem_rotateList {α : Type*} (xs : List α) (hpos : 0 < xs.length)
    (rot i : ℕ) (hi : i < (rotateList xs rot).length) :
    (rotateList xs rot)[i]'hi = xs[(rot + i) % xs.length]'(Nat.mod_lt _ hpos) := by
  have hi_lt : i < xs.length := (rotateList_length xs rot) ▸ hi
  let r := rot % xs.length
  have hr : r < xs.length := Nat.mod_lt _ hpos
  have hi' : i < (xs.drop r ++ xs.take r).length := by simp; omega
  have hget : (rotateList xs rot)[i]'hi = (xs.drop r ++ xs.take r)[i]'hi' := rfl
  rw [hget]
  have hmod_add : (rot + i) % xs.length = (r + i) % xs.length := by
    conv_lhs => rw [← Nat.div_add_mod rot xs.length]
    have hsp : xs.length * (rot / xs.length) + rot % xs.length + i =
        (r + i) + xs.length * (rot / xs.length) := by dsimp [r]; ring
    rw [hsp, Nat.add_mul_mod_self_left]
  by_cases hlt : i < xs.length - r
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_drop]
    congr 1
    rw [hmod_add, Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_take]
    simp only [List.length_drop]
    congr 1
    have hsp2 : r + i = (i - (xs.length - r)) + xs.length * 1 := by omega
    rw [hmod_add, hsp2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem sym_div_eq {b d c : ℕ} (hb : 2 ≤ b) (hd : d < b) (hneq : 2 * d ≠ b - 1)
    (hc : c ≤ 1) :
    (2 * d + c) / b = if b ≤ 2 * d then 1 else 0 := by
  by_cases hge : b ≤ 2 * d
  · simp only [hge, ↓reduceIte]
    have hsp : 2 * d + c = (2 * d + c - b) + b * 1 := by omega
    rw [hsp, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    exact Nat.div_eq_of_lt (by omega)

/-- **Strengthened Universal Outer-Rotation Soundness (`outer_rotation_soundness_strong`) —
100% UNCONDITIONAL**:
For EVERY valid closed `k`-run (`k ≥ 1`) periodic template `T` in an even base `b ≥ 2` at period
`p ≥ 1` (`Δ ≥ 1`, arbitrary positive slopes, arbitrary unequal `|A_0| ≠ |A_k|`) and EVERY cyclic
shift `rot < p`, there exist `M₀` and column depth `kStar` (`≥ leadConstBound` on both ends of
`Wrot := symWordIter T.b rot T.canonSegs`) such that for EVERY `m ≥ M₀`, the concrete rotated
trajectory `Wseq t := (revAddWord T.b)^[rot + t] (T.evalWord m)` evaluates `Wrot` at `m` and
`m + Δ`, realizes `T.overflowBit ((rot + t) % p)`, reaches `trajOuterState T.b p Wseq kStar` via
a non-empty `ValidOuterWalk` with `isOuterAnyHit = true`, and whenever slot `0` has `a ≠ c`
(excluding `OUTER_SYM`), locks `T.outerFirstDigit rot` and `T.outerLastDigit rot` to
`(T.b - 1) * a_{p-1}` and `(T.b - 1) * (1 - a_{p-1})`. -/
theorem outer_rotation_soundness_strong {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b)
    (rot : ℕ) (hrot : rot < p) :
    let ovRot := (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1)
    let Wrot := symWordIter T.b rot T.canonSegs
    ∃ (M₀ kStar : ℕ),
      leadConstBound Wrot ≤ kStar ∧
      leadConstBound Wrot.reverse ≤ kStar ∧
      ∀ m ≥ M₀,
        let Wseq := fun t => (revAddWord T.b)^[rot + t] (T.evalWord m)
        T.m0 ≤ m ∧
        Wseq 0 = evalSegs Wrot m ∧
        Wseq p = evalSegs Wrot (m + Δ) ∧
        (∀ t < p, stepOverflow T.b (Wseq t) = T.overflowBit ((rot + t) % p)) ∧
        (∃ (cols : List (ℕ × ℕ)),
          cols ≠ [] ∧
          ValidOuterWalk T.b ovRot true (outerRootState ovRot) cols
            (trajOuterState T.b p Wseq kStar) ∧
          isOuterAnyHit T.b ovRot (trajOuterState T.b p Wseq kStar) = true) ∧
        (∀ (h0 : 0 < (trajOuterState T.b p Wseq kStar).phases.length)
           (hlast : p - 1 < (trajOuterState T.b p Wseq kStar).phases.length),
          ((trajOuterState T.b p Wseq kStar).phases[0]'h0).a ≠
            ((trajOuterState T.b p Wseq kStar).phases[0]'h0).c →
          T.outerFirstDigit rot =
            (T.b - 1) * ((trajOuterState T.b p Wseq kStar).phases[p - 1]'hlast).a ∧
          T.outerLastDigit rot =
            (T.b - 1) * (1 - ((trajOuterState T.b p Wseq kStar).phases[p - 1]'hlast).a)) := by
  intro ovRot Wrot
  have hb : 2 ≤ T.b := hV.1
  have hp : 1 ≤ p := hCl.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hglob := global_growth_identity hV hCl
  rcases hglob.2.2.2 with ⟨M_ov, hM_ov⟩
  let Wt := fun s => symWordIter T.b s T.canonSegs
  let L₀ := (Finset.range (2 * p + 1)).sup fun s =>
    max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse)
  let kStar := L₀ + 1
  have hkStar_pos : 1 ≤ kStar := by omega
  let R := 4
  let Wmax := (Finset.range (2 * p + 1)).sup fun s =>
    max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)
  let M_iter := (Finset.range (2 * p + 1)).sup fun s =>
    Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2
  let M₀ := max T.m0 (max M_ov (max (wordThresh T.toRawSegs) (max M_iter (Wmax + kStar + R + 4))))
  have hr_mem : rot ∈ Finset.range (2 * p + 1) := Finset.mem_range.mpr (by omega)
  have hL_rot : max (leadConstBound (Wt rot)) (leadConstBound (Wt rot).reverse) ≤ L₀ :=
    Finset.le_sup (f := fun z => max (leadConstBound (Wt z)) (leadConstBound (Wt z).reverse)) hr_mem
  refine ⟨M₀, kStar,
    le_trans (le_max_left (leadConstBound Wrot) (leadConstBound Wrot.reverse))
      (le_trans hL_rot (Nat.le_succ L₀)),
    le_trans (le_max_right (leadConstBound Wrot) (leadConstBound Wrot.reverse))
      (le_trans hL_rot (Nat.le_succ L₀)), ?_⟩
  intro m hm Wseq
  have hm0 : T.m0 ≤ m := le_trans (le_max_left _ _) hm
  have hm_ov : M_ov ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm_raw : wordThresh T.toRawSegs ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
  have hm_iter_le : M_iter ≤ m :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
  have hm_big : Wmax + kStar + R + 4 ≤ m :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hm
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm0
  have hWp_base : (revAddWord T.b)^[p] (T.evalWord m) = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) := hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
    apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m p) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB hb hval_m p]
    exact hCl.2.2 m hm0
  have hm_iter : ∀ s ≤ 2 * p, evalSegs (Wt s) m = (revAddWord T.b)^[s] (T.evalWord m) := by
    intro s hs
    have hs_mem : s ∈ Finset.range (2 * p + 1) := Finset.mem_range.mpr (by omega)
    have hle_M : Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun q => Classical.choose (symWordIter_spec hb q hcan0).2.2.2.2) hs_mem
    have hm_s : Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2 ≤ m :=
      le_trans hle_M hm_iter_le
    have hspec := Classical.choose_spec (symWordIter_spec hb s hcan0).2.2.2.2 m hm_s
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
    rw [hspec.1, hev]
  have hm_rot_d : Classical.choose (symWordIter_spec hb rot hcan0).2.2.2.2 ≤ m + Δ := by
    have hle_M : Classical.choose (symWordIter_spec hb rot hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun q => Classical.choose (symWordIter_spec hb q hcan0).2.2.2.2) hr_mem
    omega
  have hWp_eval : Wseq p = evalSegs Wrot (m + Δ) := by
    dsimp only [Wseq, Wrot]
    rw [Function.iterate_add_apply, hWp_base]
    have hspec := Classical.choose_spec (symWordIter_spec hb rot hcan0).2.2.2.2 (m + Δ) hm_rot_d
    have hev : evalSegs T.canonSegs (m + Δ) = T.evalWord (m + Δ) :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega)).2
    rw [hspec.1, hev]
  have hW0_eval : Wseq 0 = evalSegs Wrot m := by
    dsimp only [Wseq, Wrot]
    simpa using (hm_iter rot (by omega)).symm
  have hov_wseq : ∀ t < p, stepOverflow T.b (Wseq t) = T.overflowBit ((rot + t) % p) := by
    intro t ht
    by_cases hlt : rot + t < p
    · have hmod : (rot + t) % p = rot + t := Nat.mod_eq_of_lt hlt
      rw [hmod]
      exact hM_ov m hm_ov (rot + t) hlt
    · have hsub_lt : rot + t - p < p := by omega
      have hmod : (rot + t) % p = rot + t - p := by
        have hsp : rot + t = (rot + t - p) + p * 1 := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub_lt]
      have hseq_sp : Wseq t = (revAddWord T.b)^[rot + t - p] (T.evalWord (m + Δ)) := by
        dsimp only [Wseq]
        have hsp : rot + t = (rot + t - p) + p := by omega
        conv_lhs => rw [hsp]
        rw [Function.iterate_add_apply, hWp_base]
      rw [hmod, hseq_sp]
      exact hM_ov (m + Δ) (by omega) (rot + t - p) hsub_lt
  have hband : ∀ t ≤ p, kStar + 3 ≤ (Wseq t).length ∧
      ∀ q, L₀ ≤ q → q ≤ L₀ + 2 →
        (Wseq t).getD q 0 = T.outerFirstDigit (rot + t) ∧
        (Wseq t).reverse.getD q 0 = T.outerLastDigit (rot + t) := by
    intro t ht
    let s := rot + t
    have hs_le : s ≤ 2 * p := by omega
    have hs_mem : s ∈ Finset.range (2 * p + 1) := Finset.mem_range.mpr (by omega)
    have hL_le : max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse) ≤ L₀ :=
      Finset.le_sup (f := fun z => max (leadConstBound (Wt z)) (leadConstBound (Wt z).reverse)) hs_mem
    have hW_le : max (wordThresh (Wt s)) (wordThresh (Wt s).reverse) ≤ Wmax :=
      Finset.le_sup (f := fun z => max (wordThresh (Wt z)) (wordThresh (Wt z).reverse)) hs_mem
    have hct := (symWordIter_spec hb s hcan0).1
    have hsl_s : 0 < totalSlope (Wt s) := by
      rw [(symWordIter_spec hb s hcan0).2.1]; exact hV.totalSlope_pos
    have hb0 := take_evalSegs_stabilizes_and_band (W := Wt s) (K := L₀)
      (R := kStar + 3 - leadConstBound (Wt s))
      hct.1 hsl_s (by have := le_max_left (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse); omega)
      (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
    have hlen_ge : kStar + 3 ≤ (Wseq t).length := by
      dsimp only [Wseq]
      rw [← hm_iter s hs_le]
      have := hb0.2.1; omega
    refine ⟨hlen_ge, fun q hq_lb hq_ub => ?_⟩
    have hb1 := take_evalSegs_stabilizes_and_band (W := Wt s) (K := q)
      (R := kStar + 3 - leadConstBound (Wt s))
      hct.1 hsl_s (by have := le_max_left (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse); omega)
      (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
    have hb2 := take_evalSegs_stabilizes_and_band (W := (Wt s).reverse) (K := q)
      (R := kStar + 3 - leadConstBound (Wt s).reverse)
      (fun x hx => hct.1 x (List.mem_reverse.mp hx))
      (by rw [totalSlope_reverse]; exact hsl_s)
      (by have := le_max_right (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse); omega)
      (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
    rcases hb1.2.2 with ⟨_, hv1⟩
    rcases hb2.2.2 with ⟨_, hv2⟩
    have heq_w : evalSegs (Wt s) m = Wseq t := hm_iter s hs_le
    have heq_r : evalSegs (Wt s).reverse m = (Wseq t).reverse := by
      rw [← evalSegs_reverse, heq_w]
    refine ⟨?_, ?_⟩
    · rw [getD_eq_getElem_of_lt _ _ (by omega)]
      exact (getElem_of_eq heq_w.symm).trans hv1
    · rw [getD_eq_getElem_of_lt _ _ (by simp; omega)]
      exact (getElem_of_eq heq_r.symm).trans hv2
  have hclose_col : ∀ d < kStar,
      (Wseq p).getD d 0 = (Wseq 0).getD d 0 ∧
      (Wseq p).reverse.getD d 0 = (Wseq 0).reverse.getD d 0 := by
    intro d hd
    have hW_le : max (wordThresh (Wt rot)) (wordThresh (Wt rot).reverse) ≤ Wmax :=
      Finset.le_sup (f := fun z => max (wordThresh (Wt z)) (wordThresh (Wt z).reverse)) hr_mem
    have hct := (symWordIter_spec hb rot hcan0).1
    have hsl_r : 0 < totalSlope (Wt rot) := by
      rw [(symWordIter_spec hb rot hcan0).2.1]; exact hV.totalSlope_pos
    have hstab_hi := (take_evalSegs_stabilizes_and_band (W := Wt rot) (K := L₀)
      (R := kStar + 1 - leadConstBound (Wt rot))
      hct.1 hsl_r (by have := le_max_left (leadConstBound (Wt rot)) (leadConstBound (Wt rot).reverse); omega)
      (by omega) (m₁ := m + Δ) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)).1
    have hstab_lo := (take_evalSegs_stabilizes_and_band (W := (Wt rot).reverse) (K := L₀)
      (R := kStar + 1 - leadConstBound (Wt rot).reverse)
      (fun x hx => hct.1 x (List.mem_reverse.mp hx))
      (by rw [totalSlope_reverse]; exact hsl_r)
      (by have := le_max_right (leadConstBound (Wt rot)) (leadConstBound (Wt rot).reverse); omega)
      (by omega) (m₁ := m + Δ) (m₂ := m)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
      (by have := le_trans (le_max_right _ _) hW_le; omega)).1
    rw [← evalSegs_reverse, ← evalSegs_reverse] at hstab_lo
    change (evalSegs Wrot (m + Δ)).take _ = (evalSegs Wrot m).take _ at hstab_hi
    change (evalSegs Wrot (m + Δ)).reverse.take _ = (evalSegs Wrot m).reverse.take _ at hstab_lo
    rw [← hWp_eval, ← hW0_eval] at hstab_hi hstab_lo
    have hlen_p := (hband p (le_refl p)).1
    have hlen_0 := (hband 0 (by omega)).1
    have hadd_hi : leadConstBound (Wt rot) + (kStar + 1 - leadConstBound (Wt rot)) = kStar + 1 := by
      have := le_max_left (leadConstBound (Wt rot)) (leadConstBound (Wt rot).reverse); omega
    have hadd_lo : leadConstBound (Wt rot).reverse + (kStar + 1 - leadConstBound (Wt rot).reverse) = kStar + 1 := by
      have := le_max_right (leadConstBound (Wt rot)) (leadConstBound (Wt rot).reverse); omega
    rw [hadd_hi] at hstab_hi
    rw [hadd_lo] at hstab_lo
    refine ⟨?_, ?_⟩
    · have hg : ((Wseq p).take (kStar + 1))[d]'(by simp; omega) =
          ((Wseq 0).take (kStar + 1))[d]'(by simp; omega) := getElem_of_eq hstab_hi
      simp only [List.getElem_take] at hg
      rw [getD_eq_getElem_of_lt _ _ (by omega), getD_eq_getElem_of_lt _ _ (by omega)]
      exact hg
    · have hg : ((Wseq p).reverse.take (kStar + 1))[d]'(by simp; omega) =
          ((Wseq 0).reverse.take (kStar + 1))[d]'(by simp; omega) := getElem_of_eq hstab_lo
      simp only [List.getElem_take] at hg
      rw [getD_eq_getElem_of_lt _ _ (by simp; omega), getD_eq_getElem_of_lt _ _ (by simp; omega)]
      exact hg
  let σ := fun d => trajOuterState T.b p Wseq d
  have hov_eq : (List.range p).map (fun t => stepOverflow T.b (Wseq t) == 1) = ovRot := by
    apply List.ext_getElem (by simp [ovRot])
    intro t ht1 _
    simp only [List.getElem_map, List.getElem_range, ovRot, hov_wseq t (by simpa using ht1)]
  have hroot_eq : σ 0 = outerRootState ovRot := by
    unfold σ trajOuterState outerRootState
    rw [← hov_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    have ht_lt : t < p := List.mem_range.mp ht
    have hv_t : ValidMSB T.b (Wseq t) := revAddWord_iterate_valid hb hval_m (rot + t)
    have hlen_t : 0 < (Wseq t).length := by have := (hband t (by omega)).1; omega
    have hlaw := revAddWord_column_laws hb hv_t hlen_t
    simp only [Function.comp_apply, carryAt_zero, msbCarry_zero]
    have hov_le : stepOverflow T.b (Wseq t) ≤ 1 :=
      addLSBAux_carry_le (by omega) _ _ 0 List.length_reverse
        (fun x hx => hv_t.2.1 x (List.mem_reverse.mp hx)) hv_t.2.1 (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with h0 | h1
    · simp [h0]
    · have hw1 : Wseq (t + 1) = revAddWord T.b (Wseq t) := by
        dsimp only [Wseq]
        rw [Nat.add_succ, Function.iterate_succ_apply']
      have hd0 : (Wseq (t + 1)).getD 0 0 = 1 := by
        rw [hw1]
        exact (hlaw.2.2.2 h1).2.1
      rw [hd0]
      simp [h1]
  have hstep_σ : ∀ d < kStar,
      σ (d + 1) ∈ outerStep T.b ovRot (d == 0) (σ d)
        ((Wseq 0).getD d 0) ((Wseq 0).reverse.getD d 0) := by
    intro d hd
    have hne_rng : List.range p ≠ [] := by simp; omega
    have htraj := stepPhasesList_traj T.b (W := Wseq) (List.range p) d
      (fun t ht => by
        have ht_lt : t < p := List.mem_range.mp ht
        refine ⟨revAddWord_iterate_valid hb hval_m (rot + t), ?_, ?_⟩
        · have := (hband t (by omega)).1; omega
        · dsimp only [Wseq]; rw [Nat.add_succ, Function.iterate_succ_apply'])
      hb 0 hne_rng (by cases p with | zero => omega | succ p' => simp [List.range_succ_eq_map])
      (fun i hi => by simp)
    have hlast_rng : (List.range p).getLast hne_rng = p - 1 := by
      rw [List.getLast_eq_getElem]
      simp
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hlast_rng, hp1, hov_eq] at htraj
    have hcl_d := hclose_col d hd
    rw [hcl_d.1, hcl_d.2] at htraj
    unfold outerStep
    have hv0 : ValidMSB T.b (Wseq 0) := revAddWord_iterate_valid hb hval_m rot
    have hd_len0 : d < (Wseq 0).length := by have := (hband 0 (by omega)).1; omega
    have hhi_lt : (Wseq 0).getD d 0 < T.b := by
      rw [getD_eq_getElem_of_lt _ _ hd_len0]
      exact hv0.2.1 _ (List.getElem_mem _)
    have hlo_lt : (Wseq 0).reverse.getD d 0 < T.b := by
      rw [getD_eq_getElem_of_lt _ _ (by simp [hd_len0])]
      exact hv0.2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
    have hroot_hi : (if (d == 0) then decide (1 ≤ (Wseq 0).getD d 0) else true) = true := by
      by_cases hd0 : d = 0
      · subst hd0
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq]
        rcases List.exists_cons_of_ne_nil hv0.1 with ⟨a, tl, hw0⟩
        have ha_ne : a ≠ 0 := fun hz => hv0.2.2 (by simp [hw0, hz])
        rw [hw0]
        simp only [List.getD_cons_zero]
        omega
      · rw [beq_false_of_ne hd0]
        rfl
    have hcond : ((if d == 0 then decide (1 ≤ (Wseq 0).getD d 0) else true) &&
        decide ((Wseq 0).getD d 0 < T.b) && decide ((Wseq 0).reverse.getD d 0 < T.b)) = true := by
      rw [hroot_hi, decide_eq_true hhi_lt, decide_eq_true hlo_lt]
      rfl
    simp only [hcond, ↓reduceIte, List.mem_filterMap]
    exact ⟨(_, (σ (d + 1)).phases), htraj, by simp [σ, trajOuterState]⟩
  have hwalk_build : ∀ n ≤ kStar,
      ∃ cols : List (ℕ × ℕ), cols.length = n ∧
        ValidOuterWalk T.b ovRot true (σ 0) cols (σ n) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], rfl, .nil true (σ 0)⟩
    | succ n ih =>
      intro hle
      rcases ih (by omega) with ⟨cols, hlen_c, hw_n⟩
      have hs_n := hstep_σ n (by omega)
      have hflag : (if cols.isEmpty then true else false) = (n == 0) := by
        cases cols with
        | nil => simp at hlen_c; simp [hlen_c]
        | cons _ _ =>
          have hn0 : n ≠ 0 := by simp at hlen_c; omega
          simp [hn0]
      rw [← hflag] at hs_n
      exact ⟨cols ++ [((Wseq 0).getD n 0, (Wseq 0).reverse.getD n 0)],
        by simp [hlen_c],
        hw_n.append (.cons hs_n (.nil false _))⟩
  rcases hwalk_build kStar (le_refl kStar) with ⟨cols, hcols_len, hwalk⟩
  rw [hroot_eq] at hwalk
  have hper_prof : ∀ s, slopeProfile (Wt (s + p)) = slopeProfile (Wt s) := by
    intro s
    have hcomm : ∀ q W, IsCanonicalWord T.b W →
        symWordIter T.b q (shiftSegs W Δ) = shiftSegs (symWordIter T.b q W) Δ := by
      intro q
      induction q with
      | zero => intro _ _; rfl
      | succ q ihq =>
        intro W hW
        have hstep_sh : (symRevAddStep T.b (shiftSegs W Δ)).1 =
            shiftSegs (symRevAddStep T.b W).1 Δ := by
          have hs1 := symRevAddStep_spec hb (shiftSegs_canonical hW Δ).1
          have hs2 := symRevAddStep_spec hb hW.1
          apply canonicalWord_unique hs1.1 (shiftSegs_canonical hs2.1 Δ)
          refine ⟨max (symStepThresh T.b (shiftSegs W Δ)) (symStepThresh T.b W), fun μ hμ => ?_⟩
          simp only [max_le_iff] at hμ
          rw [(hs1.2.2.2.2.2 μ hμ.1).1, evalSegs_shiftSegs,
            ← (hs2.2.2.2.2.2 (μ + Δ) (by omega)).1, ← evalSegs_shiftSegs]
        simp only [symWordIter]
        rw [hstep_sh]
        exact ihq _ (symRevAddStep_spec hb hW.1).1
    have hadd : ∀ a c W, symWordIter T.b (a + c) W = symWordIter T.b c (symWordIter T.b a W) := by
      intro a c
      induction a with
      | zero => intro W; simp only [Nat.zero_add, symWordIter]
      | succ a iha => intro W; rw [Nat.succ_add]; exact iha (symRevAddStep T.b W).1
    dsimp only [Wt]
    rw [Nat.add_comm s p, hadd p s T.canonSegs,
      hV.symWordIter_eq_shiftSegs hCl, hcomm s T.canonSegs hcan0, slopeProfile_shiftSegs]
  have huv_per : ∀ s, T.outerFirstDigit (s + p) = T.outerFirstDigit s ∧
      T.outerLastDigit (s + p) = T.outerLastDigit s := by
    intro s
    have hp_s : slopeProfile (symWordIter T.b (s + p) T.canonSegs) =
        slopeProfile (symWordIter T.b s T.canonSegs) := hper_prof s
    simp [KRunTemplate.outerFirstDigit, KRunTemplate.outerLastDigit,
      firstGrow_eq_slopeProfile_head?, lastGrow_eq_slopeProfile_getLast?, hp_s]
  have hrig := (even_base_band_rigidity hV hCl heven).2
  have hhit_uv :
      isOuterAnyHit T.b ovRot (σ kStar) = true ∧
      ∀ (h0 : 0 < (σ kStar).phases.length) (hlast : p - 1 < (σ kStar).phases.length),
        ((σ kStar).phases[0]'h0).a ≠ ((σ kStar).phases[0]'h0).c →
        T.outerFirstDigit rot = (T.b - 1) * ((σ kStar).phases[p - 1]'hlast).a ∧
        T.outerLastDigit rot = (T.b - 1) * (1 - ((σ kStar).phases[p - 1]'hlast).a) := by
    rcases hrig with ⟨hprop_all, _⟩ | ⟨d0_base, _, hfp_base, hsym_all⟩
    · have hu_v_prop : ∀ s, (T.outerFirstDigit s = 0 ∧ T.outerLastDigit s = T.b - 1) ∨
          (T.outerFirstDigit s = T.b - 1 ∧ T.outerLastDigit s = 0) := by
        intro s
        have hdiv := (Nat.div_add_mod s p).symm
        rw [hdiv]
        generalize s / p = q
        induction q with
        | zero =>
          simpa using hprop_all (s % p) (Nat.le_of_lt (Nat.mod_lt s hp))
        | succ q ih =>
          have hsp : p * (q + 1) + s % p = (p * q + s % p) + p := by ring
          rw [hsp, (huv_per _).1, (huv_per _).2]
          exact ih
      have hslot : ∀ t < p,
          let a := carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar
          let c := msbCarry T.b (Wseq t) kStar
          let o := T.overflowBit ((rot + t) % p) == 1
          let pB := if stepOverflow T.b (Wseq t) == 1 then (Wseq (t + 1)).getD kStar 0 else 0
          a ≤ 1 ∧ c = 1 - a ∧ (o = true → pB = (T.b - 1) * a) ∧
          T.outerFirstDigit (rot + (t + 1)) = (T.b - 1) * a ∧
          T.outerLastDigit (rot + (t + 1)) = (T.b - 1) * (1 - a) := by
        intro t ht
        have hv_t : ValidMSB T.b (Wseq t) := revAddWord_iterate_valid hb hval_m (rot + t)
        have hb_t := hband t (by omega)
        have hb_t1 := hband (t + 1) (by omega)
        have hlaw0 := revAddWord_column_laws hb hv_t (d := L₀) (by omega)
        have hlaw1 := revAddWord_column_laws hb hv_t (d := kStar) (by omega)
        have ha_le : carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar ≤ 1 :=
          carryAt_le_one (by omega) List.length_reverse
            (fun x hx => hv_t.2.1 x (List.mem_reverse.mp hx)) hv_t.2.1 (by omega) kStar
        have ha0_le : carryAt T.b (Wseq t).reverse (Wseq t) 0 L₀ ≤ 1 :=
          carryAt_le_one (by omega) List.length_reverse
            (fun x hx => hv_t.2.1 x (List.mem_reverse.mp hx)) hv_t.2.1 (by omega) L₀
        have hc2_le : msbCarry T.b (Wseq t) (kStar + 1) ≤ 1 :=
          msbCarry_le_one hb hv_t (kStar + 1)
        have hdL0 := hb_t.2 L₀ (le_refl _) (by omega)
        have hdK := hb_t.2 kStar (by omega) (by omega)
        have hsum_L0 : (Wseq t)[L₀]'(by omega) + (Wseq t).reverse[L₀]'(by simp; omega) = T.b - 1 := by
          rw [← getD_eq_getElem_of_lt _ _ (by omega), ← getD_eq_getElem_of_lt _ _ (by simp; omega),
            hdL0.1, hdL0.2]
          rcases hu_v_prop (rot + t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hsum_K : (Wseq t)[kStar]'(by omega) + (Wseq t).reverse[kStar]'(by simp; omega) = T.b - 1 := by
          rw [← getD_eq_getElem_of_lt _ _ (by omega), ← getD_eq_getElem_of_lt _ _ (by simp; omega),
            hdK.1, hdK.2]
          rcases hu_v_prop (rot + t) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        have hprop0 := prop_column_div_mod hb hsum_L0 ha0_le
        have hpropK := prop_column_div_mod hb hsum_K hc2_le
        have ha_eq : carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar =
            carryAt T.b (Wseq t).reverse (Wseq t) 0 L₀ := by
          dsimp only [kStar]
          rw [hlaw0.1, hprop0.2]
        have hc_eq : msbCarry T.b (Wseq t) kStar = msbCarry T.b (Wseq t) (kStar + 1) := by
          rw [hlaw1.2.1, hpropK.2]
        have hw1_eq : Wseq (t + 1) = revAddWord T.b (Wseq t) := by
          dsimp only [Wseq]; rw [Nat.add_succ, Function.iterate_succ_apply']
        have hov_le : stepOverflow T.b (Wseq t) ≤ 1 :=
          addLSBAux_carry_le (by omega) _ _ 0 List.length_reverse
            (fun x hx => hv_t.2.1 x (List.mem_reverse.mp hx)) hv_t.2.1 (by omega)
        have hv_out : T.outerLastDigit (rot + (t + 1)) =
            (T.b - 1) * (1 - carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar) := by
          have hband_lo := (hb_t1.2 L₀ (le_refl _) (by omega)).2
          rw [← hband_lo, hw1_eq]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with ho0 | ho1
          · rcases (hlaw0.2.2.1 ho0).2 with ⟨_, h2, _, hl0⟩
            rw [getD_eq_getElem_of_lt _ _ h2, hl0, hprop0.1, ha_eq]
          · rcases (hlaw0.2.2.2 ho1).2.2 with ⟨_, h2, _, hl0⟩
            rw [getD_eq_getElem_of_lt _ _ h2, hl0, hprop0.1, ha_eq]
        have hu_out : T.outerFirstDigit (rot + (t + 1)) =
            (T.b - 1) * (1 - msbCarry T.b (Wseq t) kStar) := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with ho0 | ho1
          · have hband_hi := (hb_t1.2 kStar (by omega) (by omega)).1
            rcases (hlaw1.2.2.1 ho0).2 with ⟨h1, _, hh1, _⟩
            rw [← hband_hi, hw1_eq, getD_eq_getElem_of_lt _ _ h1, hh1, hpropK.1, hc_eq]
          · have hband_hi := (hb_t1.2 (kStar + 1) (by omega) (by omega)).1
            rcases (hlaw1.2.2.2 ho1).2.2 with ⟨h1, _, hh1, _⟩
            rw [← hband_hi, hw1_eq, getD_eq_getElem_of_lt _ _ h1, hh1, hpropK.1, hc_eq]
        have huv_sum1 : T.outerFirstDigit (rot + (t + 1)) + T.outerLastDigit (rot + (t + 1)) =
            T.b - 1 := by
          rcases hu_v_prop (rot + (t + 1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        rw [hu_out, hv_out] at huv_sum1
        have hc_le1 : msbCarry T.b (Wseq t) kStar ≤ 1 := hc_eq ▸ hc2_le
        have hc_comp : msbCarry T.b (Wseq t) kStar =
            1 - carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha | ha <;>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc_le1 with hc | hc <;>
            simp only [ha, hc] at huv_sum1 ⊢ <;> omega
        have hu_a : T.outerFirstDigit (rot + (t + 1)) =
            (T.b - 1) * carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar := by
          rw [hu_out, hc_comp]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha | ha <;> simp [ha]
        refine ⟨ha_le, hc_comp, ?_, hu_a, hv_out⟩
        intro ho_true
        have ho_val : stepOverflow T.b (Wseq t) = 1 := by
          rw [hov_wseq t ht]
          exact beq_iff_eq.mp ho_true
        simp only [ho_val, beq_self_eq_true, ↓reduceIte]
        have hband_k := (hb_t1.2 kStar (by omega) (by omega)).1
        rw [hband_k, hu_a]
      have haux_prop : ∀ ts : List ℕ, (∀ t ∈ ts, t < p) →
          isOuterPropHit T.b
            (ts.map fun t => T.overflowBit ((rot + t) % p) == 1)
            (ts.map fun t =>
              ⟨carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar,
               msbCarry T.b (Wseq t) kStar,
               if stepOverflow T.b (Wseq t) == 1 then (Wseq (t + 1)).getD kStar 0 else 0⟩) = true := by
        intro ts hts
        induction ts with
        | nil => rfl
        | cons t rest ihr =>
          have hs := hslot t (hts t (List.mem_cons_self ..))
          have ihr' := ihr (fun q hq => hts q (List.mem_cons_of_mem t hq))
          simp only [List.map_cons, isOuterPropHit, Bool.and_eq_true]
          refine ⟨⟨⟨decide_eq_true hs.1, beq_iff_eq.mpr hs.2.1⟩, ?_⟩, ihr'⟩
          by_cases ho : (T.overflowBit ((rot + t) % p) == 1) = true
          · rw [ho, Bool.not_true, Bool.false_or, beq_iff_eq]
            exact hs.2.2.1 ho
          · simp [ho]
      refine ⟨?_, ?_⟩
      · unfold isOuterAnyHit
        simp only [Bool.or_eq_true]
        left
        exact haux_prop (List.range p) (fun _ ht => List.mem_range.mp ht)
      · intro _ hlast _
        have hsl := hslot (p - 1) (by omega)
        have hadd_p : rot + (p - 1 + 1) = rot + p := by omega
        have hphase_a : ((σ kStar).phases[p - 1]'hlast).a =
            carryAt T.b (Wseq (p - 1)).reverse (Wseq (p - 1)) 0 kStar := by
          simp only [σ, trajOuterState, List.getElem_map, List.getElem_range]
        rw [hphase_a, ← (huv_per rot).1, ← (huv_per rot).2, ← hadd_p]
        exact ⟨hsl.2.2.2.1, hsl.2.2.2.2⟩
    · let dRot := (symDigitMap T.b)^[rot] d0_base
      have hdRot_lt : dRot < T.b := by
        have hu_rot := (hsym_all rot (by omega)).1
        have hb0 := (hband 0 (by omega)).2 L₀ (le_refl _) (by omega)
        have hv0 : ValidMSB T.b (Wseq 0) := revAddWord_iterate_valid hb hval_m rot
        have hd_lt0 : L₀ < (Wseq 0).length := by have := (hband 0 (by omega)).1; omega
        have hlt : (Wseq 0).getD L₀ 0 < T.b := by
          rw [getD_eq_getElem_of_lt _ _ hd_lt0]; exact hv0.2.1 _ (List.getElem_mem _)
        rw [hb0.1, Nat.add_zero, hu_rot] at hlt
        exact hlt
      have hu_v_sym : ∀ s, T.outerFirstDigit s = (symDigitMap T.b)^[s] d0_base ∧
          T.outerLastDigit s = (symDigitMap T.b)^[s] d0_base ∧
          2 * ((symDigitMap T.b)^[s] d0_base) ≠ T.b - 1 := by
        intro s
        have hdiv := (Nat.div_add_mod s p).symm
        rw [hdiv]
        generalize s / p = q
        induction q with
        | zero =>
          have hs0 := hsym_all (s % p) (Nat.le_of_lt (Nat.mod_lt s hp))
          simp only [Nat.mul_zero, Nat.zero_add]
          exact ⟨hs0.1, hs0.2.1, hs0.1 ▸ hs0.2.2⟩
        | succ q ih =>
          have hsp : p * (q + 1) + s % p = (p * q + s % p) + p := by ring
          have hfp_iter : (symDigitMap T.b)^[(p * q + s % p) + p] d0_base =
              (symDigitMap T.b)^[p * q + s % p] d0_base := by
            rw [Function.iterate_add_apply, hfp_base]
          rw [hsp, (huv_per _).1, (huv_per _).2, hfp_iter]
          exact ih
      have hsym_slot : ∀ t < p,
          let d_t := (symDigitMap T.b)^[t] dRot
          let h := if T.b ≤ 2 * d_t then 1 else 0
          let dn := (2 * d_t + h) % T.b
          2 * d_t ≠ T.b - 1 ∧
          dn = (symDigitMap T.b)^[t + 1] dRot ∧
          carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar = h ∧
          msbCarry T.b (Wseq t) kStar = h ∧
          (if stepOverflow T.b (Wseq t) == 1 then (Wseq (t + 1)).getD kStar 0 else 0) =
            (if T.overflowBit ((rot + t) % p) == 1 then dn else 0) := by
        intro t ht d_t h dn
        have hd_t_eq : d_t = (symDigitMap T.b)^[rot + t] d0_base := by
          dsimp only [d_t, dRot]
          rw [Nat.add_comm rot t, Function.iterate_add_apply]
        have hneq : 2 * d_t ≠ T.b - 1 := hd_t_eq ▸ (hu_v_sym (rot + t)).2.2
        have hdn_eq : dn = (symDigitMap T.b)^[t + 1] dRot := by
          rw [Function.iterate_succ_apply']
          rfl
        have hv_t : ValidMSB T.b (Wseq t) := revAddWord_iterate_valid hb hval_m (rot + t)
        have hb_t := hband t (by omega)
        have hb_t1 := hband (t + 1) (by omega)
        have hlaw0 := revAddWord_column_laws hb hv_t (d := L₀) (by omega)
        have hlaw1 := revAddWord_column_laws hb hv_t (d := kStar) (by omega)
        have ha0_le : carryAt T.b (Wseq t).reverse (Wseq t) 0 L₀ ≤ 1 :=
          carryAt_le_one (by omega) List.length_reverse
            (fun x hx => hv_t.2.1 x (List.mem_reverse.mp hx)) hv_t.2.1 (by omega) L₀
        have hc2_le : msbCarry T.b (Wseq t) (kStar + 1) ≤ 1 :=
          msbCarry_le_one hb hv_t (kStar + 1)
        have hdL0 := hb_t.2 L₀ (le_refl _) (by omega)
        have hdK := hb_t.2 kStar (by omega) (by omega)
        have hsum_L0 : (Wseq t)[L₀]'(by omega) + (Wseq t).reverse[L₀]'(by simp; omega) = 2 * d_t := by
          rw [← getD_eq_getElem_of_lt _ _ (by omega), ← getD_eq_getElem_of_lt _ _ (by simp; omega),
            hdL0.1, hdL0.2, (hu_v_sym (rot + t)).1, (hu_v_sym (rot + t)).2.1, ← hd_t_eq]
          omega
        have hsum_K : (Wseq t)[kStar]'(by omega) + (Wseq t).reverse[kStar]'(by simp; omega) = 2 * d_t := by
          rw [← getD_eq_getElem_of_lt _ _ (by omega), ← getD_eq_getElem_of_lt _ _ (by simp; omega),
            hdK.1, hdK.2, (hu_v_sym (rot + t)).1, (hu_v_sym (rot + t)).2.1, ← hd_t_eq]
          omega
        have hd_lt_t : d_t < T.b := by
          have h1 : (Wseq t)[L₀]'(by omega) < T.b := hv_t.2.1 _ (List.getElem_mem _)
          have h2 : (Wseq t).reverse[L₀]'(by simp; omega) < T.b :=
            hv_t.2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
          omega
        have hdiv_sym : ∀ c ≤ 1, (2 * d_t + c) / T.b = h :=
          fun c hc => sym_div_eq hb hd_lt_t hneq hc
        have ha_eq : carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar = h := by
          dsimp only [kStar]
          rw [hlaw0.1, hsum_L0, hdiv_sym _ ha0_le]
        have hc_eq : msbCarry T.b (Wseq t) kStar = h := by
          rw [hlaw1.2.1, hsum_K, hdiv_sym _ hc2_le]
        refine ⟨hneq, hdn_eq, ha_eq, hc_eq, ?_⟩
        rw [hov_wseq t ht]
        by_cases ho : (T.overflowBit ((rot + t) % p) == 1) = true
        · simp only [ho, ↓reduceIte]
          rw [(hb_t1.2 kStar (by omega) (by omega)).1, (hu_v_sym (rot + (t + 1))).1,
            hdn_eq]
          dsimp only [dRot]
          rw [Nat.add_comm rot (t + 1), Function.iterate_add_apply]
        · simp [ho]
      refine ⟨?_, ?_⟩
      · unfold isOuterAnyHit
        simp only [Bool.or_eq_true]
        right
        unfold isOuterSymHit
        have hfifo_emp : (σ kStar).fifo.isEmpty = true := rfl
        simp only [hfifo_emp, Bool.true_and, List.any_eq_true]
        refine ⟨dRot, List.mem_range.mpr hdRot_lt, ?_⟩
        have hbuild_aux : ∀ ts : List ℕ,
            ∀ t0, (∀ (i : ℕ) (hi : i < ts.length), ts[i]'hi = t0 + i) →
            t0 + ts.length ≤ p →
            buildSymPhasesAux T.b
              (ts.map fun t => T.overflowBit ((rot + t) % p) == 1)
              ((symDigitMap T.b)^[t0] dRot) =
            some ((symDigitMap T.b)^[t0 + ts.length] dRot,
              ts.map fun t =>
                ⟨carryAt T.b (Wseq t).reverse (Wseq t) 0 kStar,
                 msbCarry T.b (Wseq t) kStar,
                 if stepOverflow T.b (Wseq t) == 1 then (Wseq (t + 1)).getD kStar 0 else 0⟩) := by
          intro ts
          induction ts with
          | nil => intro t0 _ _; simp [buildSymPhasesAux]
          | cons t rest ihr =>
            intro t0 hidx hbound
            have ht_eq : t = t0 := by
              have h0 := hidx 0 (by simp)
              simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
            subst t
            have hs := hsym_slot t0 (by simp at hbound; omega)
            have ihr' := ihr (t0 + 1)
              (fun i hi => by
                have := hidx (i + 1) (by simpa using hi)
                simp only [List.getElem_cons_succ] at this
                omega)
              (by simp at hbound ⊢; omega)
            rw [List.map_cons, buildSymPhasesAux, beq_false_of_ne hs.1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hs.2.1, ihr']
            dsimp only
            simp only [Option.some.injEq, Prod.mk.injEq]
            refine ⟨by congr 1; simp; omega, ?_⟩
            rw [List.map_cons]
            congr 1
            rw [hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2, hs.2.1]
        have hfull := hbuild_aux (List.range p) 0 (by simp) (by simp)
        simp only [Function.iterate_zero, id_eq, Nat.zero_add, List.length_range] at hfull
        have hdRot_fp : (symDigitMap T.b)^[p] dRot = dRot := by
          dsimp only [dRot]
          rw [← Function.iterate_add_apply, Nat.add_comm p rot, Function.iterate_add_apply, hfp_base]
        have htgt : outerSymTarget T.b ovRot dRot = some (σ kStar) := by
          unfold outerSymTarget
          rw [hfull, hdRot_fp]
          simp [σ, trajOuterState]
        rw [htgt]
        exact eqPhaseSlotList_iff.mpr rfl
      · intro h0 _ hne_ac
        exfalso
        have hs0 := hsym_slot 0 (by omega)
        have hpa : ((σ kStar).phases[0]'h0).a =
            carryAt T.b (Wseq 0).reverse (Wseq 0) 0 kStar := by
          simp only [σ, trajOuterState, List.getElem_map, List.getElem_range]
        have hpc : ((σ kStar).phases[0]'h0).c = msbCarry T.b (Wseq 0) kStar := by
          simp only [σ, trajOuterState, List.getElem_map, List.getElem_range]
        rw [hpa, hpc, hs0.2.2.1, hs0.2.2.2.1] at hne_ac
        exact hne_ac rfl
  exact ⟨hm0, hW0_eval, hWp_eval, hov_wseq,
    ⟨cols, by intro hnil; rw [hnil] at hcols_len; exact Nat.succ_ne_zero _ hcols_len.symm,
      hwalk, hhit_uv.1⟩,
    hhit_uv.2⟩

/-- **Theorem 4 Step 1 (`outer_rotation_soundness`, `m1-report.md` §3) — 100% UNCONDITIONAL**:
For EVERY valid closed `k`-run (`k ≥ 1`) periodic template `T` in an even base `b ≥ 2` at period
`p ≥ 1` (`Δ ≥ 1`, arbitrary positive slopes, arbitrary unequal `|A_0| ≠ |A_k|`), and for EVERY
cyclic shift `rot < p`, there exists a non-empty valid `OuterAutomaton` walk (`cols ≠ []`) from
`outerRootState ovRot` reaching a state `stEnd` with `isOuterAnyHit T.b ovRot stEnd = true`! -/
theorem outer_rotation_soundness {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b)
    (rot : ℕ) (hrot : rot < p) :
    let ovRot := (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1)
    ∃ (cols : List (ℕ × ℕ)) (stEnd : TransducerState),
      cols ≠ [] ∧
      ValidOuterWalk T.b ovRot true (outerRootState ovRot) cols stEnd ∧
      isOuterAnyHit T.b ovRot stEnd = true := by
  rcases outer_rotation_soundness_strong hV hCl heven rot hrot with ⟨M₀, _, _, _, hM⟩
  rcases (hM M₀ (le_refl M₀)).2.2.2.2.1 with ⟨cols, hne, hwalk, hhit⟩
  exact ⟨cols, _, hne, hwalk, hhit⟩

/-! ## 5. Pure-Kernel Exhaustion of 10 Complete Periods (`p ∈ {1..7, 9, 10, 13}`) + `p = 8` Non-`(01)^4` -/

theorem mem_genBitVecs :
    ∀ (xs : List Bool) (w : ℕ),
      xs.count true ≤ w → xs ∈ genBitVecs xs.length w
  | [], _, _ => by simp [genBitVecs]
  | false :: xs, 0, h => by
    simp at h
    simp only [List.length_cons, genBitVecs, List.mem_map]
    exact ⟨xs, mem_genBitVecs xs 0 (Nat.le_of_eq h), rfl⟩
  | true :: xs, 0, h => by simp at h
  | false :: xs, w + 1, h => by
    simp at h
    simp only [List.length_cons, genBitVecs, List.mem_append, List.mem_map]
    exact Or.inl ⟨xs, mem_genBitVecs xs (w + 1) h, rfl⟩
  | true :: xs, w + 1, h => by
    simp at h
    simp only [List.length_cons, genBitVecs, List.mem_append, List.mem_map]
    exact Or.inr ⟨xs, mem_genBitVecs xs w (by omega), rfl⟩

/-- Zero-list-allocation universal quantifier over `genBitVecs n w` (stack depth `= n`). -/
def allBitVecs : ℕ → ℕ → List Bool → (List Bool → Bool) → Bool
  | 0, _, acc, k => k acc.reverse
  | n + 1, 0, acc, k => allBitVecs n 0 (false :: acc) k
  | n + 1, w + 1, acc, k =>
    allBitVecs n (w + 1) (false :: acc) k &&
    allBitVecs n w (true :: acc) k

private theorem allBitVecs_step {n w : ℕ} {acc : List Bool} {k : List Bool → Bool}
    (h0 : allBitVecs n (w + 1) (false :: acc) k = true)
    (h1 : allBitVecs n w (true :: acc) k = true) :
    allBitVecs (n + 1) (w + 1) acc k = true :=
  (Bool.and_eq_true _ _).mpr ⟨h0, h1⟩

theorem allBitVecs_true_of_count :
    ∀ (xs : List Bool) (w : ℕ) (acc : List Bool) (k : List Bool → Bool),
      xs.count true ≤ w →
      allBitVecs xs.length w acc k = true →
      k (acc.reverse ++ xs) = true
  | [], _, acc, k, _, hall => by simpa [allBitVecs] using hall
  | false :: xs, 0, acc, k, hcnt, hall => by
    simp at hcnt
    have ih := allBitVecs_true_of_count xs 0 (false :: acc) k (Nat.le_of_eq hcnt) hall
    simpa [List.reverse_cons, List.append_assoc] using ih
  | true :: xs, 0, _, _, hcnt, _ => by simp at hcnt
  | false :: xs, w + 1, acc, k, hcnt, hall => by
    simp at hcnt
    simp only [List.length_cons, allBitVecs, Bool.and_eq_true] at hall
    have ih := allBitVecs_true_of_count xs (w + 1) (false :: acc) k hcnt hall.1
    simpa [List.reverse_cons, List.append_assoc] using ih
  | true :: xs, w + 1, acc, k, hcnt, hall => by
    simp at hcnt
    simp only [List.length_cons, allBitVecs, Bool.and_eq_true] at hall
    have ih := allBitVecs_true_of_count xs w (true :: acc) k (by omega) hall.2
    simpa [List.reverse_cons, List.append_assoc] using ih

def eqBoolList : List Bool → List Bool → Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && eqBoolList xs ys
  | _, _ => false

theorem eqBoolList_iff :
    ∀ {xs ys : List Bool}, eqBoolList xs ys = true ↔ xs = ys
  | [], [] => by simp [eqBoolList]
  | [], _ :: _ => by simp [eqBoolList]
  | _ :: _, [] => by simp [eqBoolList]
  | x :: xs, y :: ys => by
    simp [eqBoolList, Bool.and_eq_true, beq_iff_eq, eqBoolList_iff]

theorem boolListLe_refl : ∀ xs : List Bool, boolListLe xs xs = true
  | [] => rfl
  | false :: xs => boolListLe_refl xs
  | true :: xs => boolListLe_refl xs

theorem boolListLe_total :
    ∀ xs ys : List Bool, xs.length = ys.length →
      boolListLe xs ys = true ∨ boolListLe ys xs = true
  | [], [], _ => Or.inl rfl
  | false :: _, true :: _, _ => Or.inl rfl
  | true :: _, false :: _, _ => Or.inr rfl
  | false :: xs, false :: ys, h => boolListLe_total xs ys (by simpa using h)
  | true :: xs, true :: ys, h => boolListLe_total xs ys (by simpa using h)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem boolListLe_trans :
    ∀ xs ys zs : List Bool,
      xs.length = ys.length → ys.length = zs.length →
      boolListLe xs ys = true → boolListLe ys zs = true → boolListLe xs zs = true
  | [], [], [], _, _, _, _ => rfl
  | false :: _, true :: _, true :: _, _, _, _, _ => rfl
  | false :: _, false :: _, true :: _, _, _, _, _ => rfl
  | true :: _, false :: _, _, _, _, h1, _ => by simp [boolListLe] at h1
  | _, true :: _, false :: _, _, _, _, h2 => by simp [boolListLe] at h2
  | false :: xs, false :: ys, false :: zs, hxy, hyz, h1, h2 =>
    boolListLe_trans xs ys zs (by simpa using hxy) (by simpa using hyz) h1 h2
  | true :: xs, true :: ys, true :: zs, hxy, hyz, h1, h2 =>
    boolListLe_trans xs ys zs (by simpa using hxy) (by simpa using hyz) h1 h2
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | _, [], _ :: _, _, h, _, _ => by simp at h
  | _, _ :: _, [], _, h, _, _ => by simp at h

theorem rotateList_add {α : Type*} (xs : List α) (r1 r2 : ℕ) :
    rotateList (rotateList xs r1) r2 = rotateList xs (r1 + r2) := by
  by_cases h0 : xs.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simp [rotateList]
  · have hpos : 0 < xs.length := by omega
    apply List.ext_getElem (by rw [rotateList_length, rotateList_length, rotateList_length])
    intro i hi1 hi2
    rw [getElem_rotateList _ (by rw [rotateList_length]; exact hpos) r2 i hi1]
    simp only [rotateList_length]
    rw [getElem_rotateList xs hpos r1 ((r2 + i) % xs.length)
        (by rw [rotateList_length]; exact Nat.mod_lt _ hpos),
      getElem_rotateList xs hpos (r1 + r2) i hi2]
    congr 1
    conv_rhs => rw [Nat.add_assoc r1 r2 i, ← Nat.div_add_mod (r2 + i) xs.length]
    have hsp : r1 + (xs.length * ((r2 + i) / xs.length) + (r2 + i) % xs.length) =
        (r1 + (r2 + i) % xs.length) + xs.length * ((r2 + i) / xs.length) := by ring
    rw [hsp, Nat.add_mul_mod_self_left]

theorem rotateList_count_true (xs : List Bool) (r : ℕ) :
    (rotateList xs r).count true = xs.count true := by
  unfold rotateList
  rw [List.count_append, Nat.add_comm, ← List.count_append, List.take_append_drop]

private theorem getLastD_eq_getLast {α : Type*} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getLastD d = xs.getLast hne := by
  simp [List.getLast?_eq_some_getLast hne]

/-- Every `Bool` list `ov` of length `p ≥ 2` containing at least one `true` and satisfying
`2 * (ov.count true) ≤ p` has a cyclic rotation `rot < p` belonging to `canonEndTrueNecklaces p`! -/
theorem exists_canonEndTrue_rotation {p : ℕ} (hp2 : 2 ≤ p) {ov : List Bool}
    (hlen : ov.length = p) (htrue : true ∈ ov) (h2le : 2 * ov.count true ≤ p) :
    ∃ r < p, rotateList ov r ∈ canonEndTrueNecklaces p := by
  obtain ⟨idx, hidx_lt, hidx_val⟩ := List.getElem_of_mem htrue
  let r0 := (idx + 1) % p
  have hr0_lt : r0 < p := Nat.mod_lt _ (by omega)
  have hr0_end : (rotateList ov r0).getLastD false = true := by
    have hlen_r : (rotateList ov r0).length = p := (rotateList_length ov r0).trans hlen
    have hne : rotateList ov r0 ≠ [] := by intro h; rw [h] at hlen_r; simp at hlen_r; omega
    rw [getLastD_eq_getLast _ _ hne, List.getLast_eq_getElem,
      getElem_rotateList ov (by omega) r0 _ (by omega)]
    rw [← hidx_val]
    congr 1
    rw [hlen_r, hlen]
    by_cases hlast : idx + 1 = p
    · have hr0_0 : r0 = 0 := by dsimp [r0]; rw [hlast, Nat.mod_self]
      rw [hr0_0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hr0_eq : r0 = idx + 1 := Nat.mod_eq_of_lt (by omega)
      have hsp : r0 + (p - 1) = idx + p * 1 := by omega
      rw [hsp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  let cands := (List.range p).filter (fun r => (rotateList ov r).getLastD false)
  have hcands_ne : cands ≠ [] := by
    intro hnil
    have hmem : r0 ∈ cands := List.mem_filter.mpr ⟨List.mem_range.mpr hr0_lt, hr0_end⟩
    rw [hnil] at hmem; exact List.not_mem_nil hmem
  have hex_min : ∀ (L : List ℕ), L ≠ [] →
      ∃ m ∈ L, ∀ x ∈ L, boolListLe (rotateList ov m) (rotateList ov x) = true := by
    intro L
    induction L with
    | nil => intro h; exact (h rfl).elim
    | cons a tl ih =>
      intro _
      cases tl with
      | nil => exact ⟨a, List.mem_singleton_self a, fun x hx => by
          simp only [List.mem_singleton] at hx; subst hx; exact boolListLe_refl _⟩
      | cons b rest =>
        rcases ih (by simp) with ⟨m, hm_mem, hm_le⟩
        rcases boolListLe_total (rotateList ov a) (rotateList ov m)
          (by rw [rotateList_length, rotateList_length]) with ham | hma
        · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact boolListLe_refl _
          · exact boolListLe_trans _ _ _
              (by rw [rotateList_length, rotateList_length])
              (by rw [rotateList_length, rotateList_length])
              ham (hm_le x hx')
        · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hma
          · exact hm_le x hx'
  rcases hex_min cands hcands_ne with ⟨rMin, hrMin_mem, hrMin_le⟩
  have hrMin_pair := List.mem_filter.mp hrMin_mem
  have hrMin_lt : rMin < p := List.mem_range.mp hrMin_pair.1
  refine ⟨rMin, hrMin_lt, ?_⟩
  have hnot_lt2 : ¬ p < 2 := by omega
  unfold canonEndTrueNecklaces
  simp only [hnot_lt2, ↓reduceIte, List.mem_filter, List.mem_map]
  let best := rotateList ov rMin
  have hbest_len : best.length = p := (rotateList_length ov rMin).trans hlen
  have hbest_ne : best ≠ [] := by intro h; rw [h] at hbest_len; simp at hbest_len; omega
  have hbest_last : best.getLast hbest_ne = true := by
    have := hrMin_pair.2
    rwa [getLastD_eq_getLast _ _ hbest_ne] at this
  have hbest_sp : best.dropLast ++ [true] = best := by
    conv_rhs => rw [← List.dropLast_append_getLast hbest_ne, hbest_last]
  refine ⟨⟨best.dropLast, ?_, hbest_sp⟩, ?_⟩
  · have hdl_len : best.dropLast.length = p - 1 := by simp [hbest_len]
    have hcnt : best.count true = best.dropLast.count true + 1 := by
      conv_lhs => rw [← hbest_sp, List.count_append]
      simp
    have hcnt_best : best.count true = ov.count true := rotateList_count_true ov rMin
    rw [← hdl_len]
    exact mem_genBitVecs best.dropLast (p / 2 - 1) (by omega)
  · unfold isCanonEndTrue
    rw [List.all_eq_true]
    intro s _
    dsimp only
    rw [rotateList_add]
    let sTot := (rMin + s) % p
    have hrot_mod : rotateList ov (rMin + s) = rotateList ov sTot := by
      unfold rotateList
      rw [hlen, Nat.mod_mod]
    rw [hrot_mod]
    by_cases hlast_s : (rotateList ov sTot).getLastD false = true
    · rw [hlast_s]
      exact hrMin_le sTot
        (List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), hlast_s⟩)
    · rw [Bool.eq_false_iff.mpr hlast_s]; rfl

/-! ### Pure-Kernel Exhaustion Certificates for `p ∈ {2, 3, 4, 5, 6, 7, 8, 9, 10, 13}` -/

def checkOvSkip10 (skipsOv : List (List Bool)) (fuel : ℕ) (pre : List Bool) : Bool :=
  let ov := pre ++ [true]
  if skipsOv.any (fun s => eqBoolList ov s) then true
  else if isCanonEndTrue ov then
    outerTreeSkipList10 ov (symTgts10 ov) [] fuel true (outerRootState ov).phases
  else true

theorem base10_outer_empty_p2_to_p7 :
    allBitVecs 1 0 [] (checkOvSkip10 [] 6) = true ∧
    allBitVecs 2 0 [] (checkOvSkip10 [] 6) = true ∧
    allBitVecs 3 1 [] (checkOvSkip10 [] 8) = true ∧
    allBitVecs 4 1 [] (checkOvSkip10 [] 8) = true ∧
    allBitVecs 5 2 [] (checkOvSkip10 [] 6) = true ∧
    allBitVecs 6 2 [] (checkOvSkip10 [] 12) = true := by
  decide

/-- Cut-point decomposition for the two `> 1,300`-node trees at `p = 9` (`≤ 421` nodes per piece). -/
def ov9Big1 : List Bool := [false, false, false, true, false, false, false, true, true]
def ov9Big2 : List Bool := [false, false, true, false, true, false, true, false, true]

private def ov9Big1Cuts : List (List PhaseSlot) :=
  [ [⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 7⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 1, 8⟩, ⟨0, 1, 8⟩],
    [⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 2⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 5⟩, ⟨0, 1, 6⟩],
    [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 3⟩, ⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 6⟩] ]

private def ov9Big2Cuts : List (List PhaseSlot) :=
  [ [⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 8⟩, ⟨0, 1, 0⟩, ⟨1, 1, 9⟩, ⟨0, 1, 0⟩, ⟨1, 0, 8⟩, ⟨1, 1, 0⟩, ⟨1, 0, 2⟩],
    [⟨1, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 6⟩, ⟨1, 1, 0⟩, ⟨0, 1, 9⟩],
    [⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 8⟩, ⟨1, 1, 0⟩, ⟨0, 1, 4⟩, ⟨0, 1, 0⟩, ⟨1, 0, 6⟩, ⟨1, 0, 0⟩, ⟨0, 1, 6⟩],
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 0⟩, ⟨1, 0, 8⟩, ⟨1, 1, 0⟩, ⟨1, 1, 4⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩] ]

private theorem p9_b1_c0 : outerTreeSkipList10 ov9Big1 (symTgts10 ov9Big1) [] 17 false (ov9Big1Cuts[0]'(by decide)) = true := by decide
private theorem p9_b1_c1 : outerTreeSkipList10 ov9Big1 (symTgts10 ov9Big1) (ov9Big1Cuts.take 1) 17 false (ov9Big1Cuts[1]'(by decide)) = true := by decide
private theorem p9_b1_c2 : outerTreeSkipList10 ov9Big1 (symTgts10 ov9Big1) (ov9Big1Cuts.take 2) 17 false (ov9Big1Cuts[2]'(by decide)) = true := by decide
private theorem p9_b1_root : outerTreeSkipList10 ov9Big1 (symTgts10 ov9Big1) ov9Big1Cuts 17 true (outerRootState ov9Big1).phases = true := by decide

private theorem p9_b2_c0 : outerTreeSkipList10 ov9Big2 (symTgts10 ov9Big2) [] 17 false (ov9Big2Cuts[0]'(by decide)) = true := by decide
private theorem p9_b2_c1 : outerTreeSkipList10 ov9Big2 (symTgts10 ov9Big2) (ov9Big2Cuts.take 1) 17 false (ov9Big2Cuts[1]'(by decide)) = true := by decide
private theorem p9_b2_c2 : outerTreeSkipList10 ov9Big2 (symTgts10 ov9Big2) (ov9Big2Cuts.take 2) 17 false (ov9Big2Cuts[2]'(by decide)) = true := by decide
private theorem p9_b2_c3 : outerTreeSkipList10 ov9Big2 (symTgts10 ov9Big2) (ov9Big2Cuts.take 3) 17 false (ov9Big2Cuts[3]'(by decide)) = true := by decide
private theorem p9_b2_root : outerTreeSkipList10 ov9Big2 (symTgts10 ov9Big2) ov9Big2Cuts 17 true (outerRootState ov9Big2).phases = true := by decide

private theorem p9_rest_0 : allBitVecs 7 3 [false] (checkOvSkip10 [ov9Big1, ov9Big2] 17) = true := by decide
private theorem p9_rest_1 : allBitVecs 7 2 [true] (checkOvSkip10 [ov9Big1, ov9Big2] 17) = true := by decide

theorem base10_outer_empty_p9_all (ov : List Bool) (hmem : ov ∈ canonEndTrueNecklaces 9)
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState} (hne : cols ≠ [])
    (hwalk : ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd) :
    isOuterAnyHit 10 ov stEnd = false := by
  by_cases hb1 : ov = ov9Big1
  · subst hb1
    have hs1 : ∀ sk ∈ ov9Big1Cuts.take 1, ∀ w sE,
        ValidOuterWalk 10 ov9Big1 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big1 sE = false := by
      intro sk hsk w sE hw
      simp only [ov9Big1Cuts, List.take, List.mem_singleton] at hsk; subst hsk
      exact outerTreeSkipList10_sound (ovPre := [false,false,false,true,false,false,false,true])
        (by simp) 17 (by decide) p9_b1_c0 hw (Or.inl rfl)
    have hs2 : ∀ sk ∈ ov9Big1Cuts.take 2, ∀ w sE,
        ValidOuterWalk 10 ov9Big1 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big1 sE = false := by
      intro sk hsk w sE hw
      rcases List.mem_cons.mp hsk with rfl | hsk'
      · exact hs1 _ (by simp [ov9Big1Cuts]) w sE hw
      · simp at hsk'; subst hsk'
        exact outerTreeSkipList10_sound (ovPre := [false,false,false,true,false,false,false,true])
          hs1 17 (by decide) p9_b1_c1 hw (Or.inl rfl)
    have hs3 : ∀ sk ∈ ov9Big1Cuts, ∀ w sE,
        ValidOuterWalk 10 ov9Big1 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big1 sE = false := by
      intro sk hsk w sE hw
      rcases List.mem_cons.mp hsk with rfl | hsk1
      · exact hs2 _ (by simp [ov9Big1Cuts]) w sE hw
      · rcases List.mem_cons.mp hsk1 with rfl | hsk2
        · exact hs2 _ (by simp [ov9Big1Cuts]) w sE hw
        · simp only [List.mem_singleton] at hsk2; subst hsk2
          exact outerTreeSkipList10_sound (ovPre := [false,false,false,true,false,false,false,true])
            hs2 17 (by decide) p9_b1_c2 hw (Or.inl rfl)
    exact outerTreeSkipList10_sound (ovPre := [false,false,false,true,false,false,false,true])
      hs3 17 (by decide) p9_b1_root hwalk (Or.inr hne)
  · by_cases hb2 : ov = ov9Big2
    · subst hb2
      have hs1 : ∀ sk ∈ ov9Big2Cuts.take 1, ∀ w sE,
          ValidOuterWalk 10 ov9Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big2 sE = false := by
        intro sk hsk w sE hw
        simp only [ov9Big2Cuts, List.take, List.mem_singleton] at hsk; subst hsk
        exact outerTreeSkipList10_sound (ovPre := [false,false,true,false,true,false,true,false])
          (by simp) 17 (by decide) p9_b2_c0 hw (Or.inl rfl)
      have hs2 : ∀ sk ∈ ov9Big2Cuts.take 2, ∀ w sE,
          ValidOuterWalk 10 ov9Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk'
        · exact hs1 _ (by simp [ov9Big2Cuts]) w sE hw
        · simp at hsk'; subst hsk'
          exact outerTreeSkipList10_sound (ovPre := [false,false,true,false,true,false,true,false])
            hs1 17 (by decide) p9_b2_c1 hw (Or.inl rfl)
      have hs3 : ∀ sk ∈ ov9Big2Cuts.take 3, ∀ w sE,
          ValidOuterWalk 10 ov9Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk1
        · exact hs2 _ (by simp [ov9Big2Cuts]) w sE hw
        · rcases List.mem_cons.mp hsk1 with rfl | hsk2
          · exact hs2 _ (by simp [ov9Big2Cuts]) w sE hw
          · simp at hsk2; subst hsk2
            exact outerTreeSkipList10_sound (ovPre := [false,false,true,false,true,false,true,false])
              hs2 17 (by decide) p9_b2_c2 hw (Or.inl rfl)
      have hs4 : ∀ sk ∈ ov9Big2Cuts, ∀ w sE,
          ValidOuterWalk 10 ov9Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov9Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk1
        · exact hs3 _ (by simp [ov9Big2Cuts]) w sE hw
        · rcases List.mem_cons.mp hsk1 with rfl | hsk2
          · exact hs3 _ (by simp [ov9Big2Cuts]) w sE hw
          · rcases List.mem_cons.mp hsk2 with rfl | hsk3
            · exact hs3 _ (by simp [ov9Big2Cuts]) w sE hw
            · simp only [List.mem_singleton] at hsk3; subst hsk3
              exact outerTreeSkipList10_sound (ovPre := [false,false,true,false,true,false,true,false])
                hs3 17 (by decide) p9_b2_c3 hw (Or.inl rfl)
      exact outerTreeSkipList10_sound (ovPre := [false,false,true,false,true,false,true,false])
        hs4 17 (by decide) p9_b2_root hwalk (Or.inr hne)
    · unfold canonEndTrueNecklaces at hmem
      simp only [show ¬ (9 < 2) by decide, ↓reduceIte, List.mem_filter, List.mem_map] at hmem
      rcases hmem with ⟨⟨pre, hpre_gen, rfl⟩, hcanon⟩
      have hall8 : allBitVecs 8 3 [] (checkOvSkip10 [ov9Big1, ov9Big2] 17) = true :=
        allBitVecs_step p9_rest_0 p9_rest_1
      have hlen_cnt : ∀ n w (xs : List Bool), xs ∈ genBitVecs n w → xs.length = n ∧ xs.count true ≤ w := by
        intro n
        induction n with
        | zero => intro w xs h; simp [genBitVecs] at h; subst h; simp
        | succ n ih =>
          intro w xs h
          cases w with
          | zero =>
            simp only [genBitVecs, List.mem_map] at h
            rcases h with ⟨ys, hy, rfl⟩
            have ihy := ih 0 ys hy; simp [ihy.1, ihy.2]
          | succ w =>
            simp only [genBitVecs, List.mem_append, List.mem_map] at h
            rcases h with ⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩
            · have ihy := ih (w + 1) ys hy; simp [ihy.1, ihy.2]
            · have ihy := ih w ys hy; simp [ihy.1]; omega
      rcases hlen_cnt 8 3 pre hpre_gen with ⟨hplen, hpcnt⟩
      rw [← hplen] at hall8
      have hchk := allBitVecs_true_of_count pre 3 [] _ hpcnt hall8
      simp only [List.reverse_nil, List.nil_append, checkOvSkip10] at hchk
      have hnot_sk : ([ov9Big1, ov9Big2].any (fun s => eqBoolList (pre ++ [true]) s)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, eqBoolList_iff] at hany
        rcases hany with h1 | h2
        · exact hb1 h1
        · exact hb2 h2
      simp only [hnot_sk, Bool.false_eq_true, ↓reduceIte, hcanon] at hchk
      exact outerTreeSkipList10_sound (by simp) 17 (by simp [outerRootState]) hchk hwalk (Or.inr hne)

private theorem p10_00 : allBitVecs 7 4 [false, false] (checkOvSkip10 [] 6) = true := by decide
private theorem p10_01 : allBitVecs 7 3 [true, false] (checkOvSkip10 [] 6) = true := by decide
private theorem p10_1  : allBitVecs 8 3 [true] (checkOvSkip10 [] 6) = true := by decide

theorem base10_outer_empty_p10 :
    allBitVecs 9 4 [] (checkOvSkip10 [] 6) = true :=
  allBitVecs_step (allBitVecs_step p10_00 p10_01) p10_1

/-- Cut-point decomposition for the three `> 550`-node trees at `p = 13` (`≤ 449` nodes per piece). -/
def ov13Big1 : List Bool := [false, false, false, true, false, false, false, true, false, false, false, true, true]
def ov13Big2 : List Bool := [false, false, false, true, false, false, false, true, false, false, true, false, true]
def ov13Big3 : List Bool := [false, false, false, false, true, false, true, false, true, false, false, true, true]

private def ov13Big1Cut : List PhaseSlot :=
  [⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩,
   ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩]

private def ov13Big2Cuts : List (List PhaseSlot) :=
  [ [⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 8⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 0, 8⟩,
     ⟨1, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 3⟩, ⟨1, 0, 0⟩, ⟨0, 0, 3⟩],
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 1, 9⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 8⟩,
     ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 3⟩, ⟨0, 1, 0⟩, ⟨1, 0, 5⟩],
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 8⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 7⟩,
     ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 3⟩, ⟨0, 1, 0⟩, ⟨1, 0, 5⟩],
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 8⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 7⟩,
     ⟨1, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, 5⟩] ]

private def ov13Big3Cuts : List (List PhaseSlot) :=
  [ [⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 1, 1⟩, ⟨0, 0, 0⟩, ⟨1, 1, 7⟩, ⟨1, 1, 0⟩,
     ⟨0, 0, 5⟩, ⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 9⟩],
    [⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 1, 1⟩, ⟨0, 0, 0⟩, ⟨1, 0, 6⟩, ⟨1, 1, 0⟩,
     ⟨0, 1, 6⟩, ⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 9⟩] ]

private theorem p13_b1_c0 : outerTreeSkipList10 ov13Big1 (symTgts10 ov13Big1) [] 9 false ov13Big1Cut = true := by decide
private theorem p13_b1_root : outerTreeSkipList10 ov13Big1 (symTgts10 ov13Big1) [ov13Big1Cut] 9 true (outerRootState ov13Big1).phases = true := by decide

private theorem p13_b2_c0 : outerTreeSkipList10 ov13Big2 (symTgts10 ov13Big2) [] 9 false (ov13Big2Cuts[0]'(by decide)) = true := by decide
private theorem p13_b2_c1 : outerTreeSkipList10 ov13Big2 (symTgts10 ov13Big2) (ov13Big2Cuts.take 1) 9 false (ov13Big2Cuts[1]'(by decide)) = true := by decide
private theorem p13_b2_c2 : outerTreeSkipList10 ov13Big2 (symTgts10 ov13Big2) (ov13Big2Cuts.take 2) 9 false (ov13Big2Cuts[2]'(by decide)) = true := by decide
private theorem p13_b2_c3 : outerTreeSkipList10 ov13Big2 (symTgts10 ov13Big2) (ov13Big2Cuts.take 3) 9 false (ov13Big2Cuts[3]'(by decide)) = true := by decide
private theorem p13_b2_root : outerTreeSkipList10 ov13Big2 (symTgts10 ov13Big2) ov13Big2Cuts 9 true (outerRootState ov13Big2).phases = true := by decide

private theorem p13_b3_c0 : outerTreeSkipList10 ov13Big3 (symTgts10 ov13Big3) [] 9 false (ov13Big3Cuts[0]'(by decide)) = true := by decide
private theorem p13_b3_c1 : outerTreeSkipList10 ov13Big3 (symTgts10 ov13Big3) (ov13Big3Cuts.take 1) 9 false (ov13Big3Cuts[1]'(by decide)) = true := by decide
private theorem p13_b3_root : outerTreeSkipList10 ov13Big3 (symTgts10 ov13Big3) ov13Big3Cuts 9 true (outerRootState ov13Big3).phases = true := by decide

private theorem p13_s00000    : allBitVecs 7 5 [false, false, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s00001_0  : allBitVecs 6 4 [false, true, false, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s00001_1  : allBitVecs 6 3 [true, true, false, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0001_00  : allBitVecs 6 4 [false, false, true, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0001_01  : allBitVecs 6 3 [true, false, true, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0001_10  : allBitVecs 6 3 [false, true, true, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0001_11  : allBitVecs 6 2 [true, true, true, false, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0010_00  : allBitVecs 6 4 [false, false, false, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0010_01  : allBitVecs 6 3 [true, false, false, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0010_10  : allBitVecs 6 3 [false, true, false, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0010_11  : allBitVecs 6 2 [true, true, false, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0011_0   : allBitVecs 7 3 [false, true, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s0011_1   : allBitVecs 7 2 [true, true, true, false, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s010      : allBitVecs 9 4 [false, true, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s011      : allBitVecs 9 3 [true, true, false] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s10       : allBitVecs 10 4 [false, true] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide
private theorem p13_s11       : allBitVecs 10 3 [true, true] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by decide

theorem base10_outer_empty_p13_all (ov : List Bool) (hmem : ov ∈ canonEndTrueNecklaces 13)
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState} (hne : cols ≠ [])
    (hwalk : ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd) :
    isOuterAnyHit 10 ov stEnd = false := by
  by_cases hb1 : ov = ov13Big1
  · subst hb1
    have hs1 : ∀ sk ∈ [ov13Big1Cut], ∀ w sE,
        ValidOuterWalk 10 ov13Big1 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big1 sE = false := by
      intro sk hsk w sE hw
      simp only [List.mem_singleton] at hsk; subst hsk
      exact outerTreeSkipList10_sound
        (ovPre := [false,false,false,true,false,false,false,true,false,false,false,true])
        (by simp) 9 (by decide) p13_b1_c0 hw (Or.inl rfl)
    exact outerTreeSkipList10_sound
      (ovPre := [false,false,false,true,false,false,false,true,false,false,false,true])
      hs1 9 (by decide) p13_b1_root hwalk (Or.inr hne)
  · by_cases hb2 : ov = ov13Big2
    · subst hb2
      have hs1 : ∀ sk ∈ ov13Big2Cuts.take 1, ∀ w sE,
          ValidOuterWalk 10 ov13Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big2 sE = false := by
        intro sk hsk w sE hw
        simp only [ov13Big2Cuts, List.take, List.mem_singleton] at hsk; subst hsk
        exact outerTreeSkipList10_sound
          (ovPre := [false,false,false,true,false,false,false,true,false,false,true,false])
          (by simp) 9 (by decide) p13_b2_c0 hw (Or.inl rfl)
      have hs2 : ∀ sk ∈ ov13Big2Cuts.take 2, ∀ w sE,
          ValidOuterWalk 10 ov13Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk'
        · exact hs1 _ (by simp [ov13Big2Cuts]) w sE hw
        · simp at hsk'; subst hsk'
          exact outerTreeSkipList10_sound
            (ovPre := [false,false,false,true,false,false,false,true,false,false,true,false])
            hs1 9 (by decide) p13_b2_c1 hw (Or.inl rfl)
      have hs3 : ∀ sk ∈ ov13Big2Cuts.take 3, ∀ w sE,
          ValidOuterWalk 10 ov13Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk1
        · exact hs2 _ (by simp [ov13Big2Cuts]) w sE hw
        · rcases List.mem_cons.mp hsk1 with rfl | hsk2
          · exact hs2 _ (by simp [ov13Big2Cuts]) w sE hw
          · simp at hsk2; subst hsk2
            exact outerTreeSkipList10_sound
              (ovPre := [false,false,false,true,false,false,false,true,false,false,true,false])
              hs2 9 (by decide) p13_b2_c2 hw (Or.inl rfl)
      have hs4 : ∀ sk ∈ ov13Big2Cuts, ∀ w sE,
          ValidOuterWalk 10 ov13Big2 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big2 sE = false := by
        intro sk hsk w sE hw
        rcases List.mem_cons.mp hsk with rfl | hsk1
        · exact hs3 _ (by simp [ov13Big2Cuts]) w sE hw
        · rcases List.mem_cons.mp hsk1 with rfl | hsk2
          · exact hs3 _ (by simp [ov13Big2Cuts]) w sE hw
          · rcases List.mem_cons.mp hsk2 with rfl | hsk3
            · exact hs3 _ (by simp [ov13Big2Cuts]) w sE hw
            · simp only [List.mem_singleton] at hsk3; subst hsk3
              exact outerTreeSkipList10_sound
                (ovPre := [false,false,false,true,false,false,false,true,false,false,true,false])
                hs3 9 (by decide) p13_b2_c3 hw (Or.inl rfl)
      exact outerTreeSkipList10_sound
        (ovPre := [false,false,false,true,false,false,false,true,false,false,true,false])
        hs4 9 (by decide) p13_b2_root hwalk (Or.inr hne)
    · by_cases hb3 : ov = ov13Big3
      · subst hb3
        have hs1 : ∀ sk ∈ ov13Big3Cuts.take 1, ∀ w sE,
            ValidOuterWalk 10 ov13Big3 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big3 sE = false := by
          intro sk hsk w sE hw
          simp only [ov13Big3Cuts, List.take, List.mem_singleton] at hsk; subst hsk
          exact outerTreeSkipList10_sound
            (ovPre := [false,false,false,false,true,false,true,false,true,false,false,true])
            (by simp) 9 (by decide) p13_b3_c0 hw (Or.inl rfl)
        have hs2 : ∀ sk ∈ ov13Big3Cuts, ∀ w sE,
            ValidOuterWalk 10 ov13Big3 false ⟨sk, []⟩ w sE → isOuterAnyHit 10 ov13Big3 sE = false := by
          intro sk hsk w sE hw
          rcases List.mem_cons.mp hsk with rfl | hsk'
          · exact hs1 _ (by simp [ov13Big3Cuts]) w sE hw
          · simp only [List.mem_singleton] at hsk'; subst hsk'
            exact outerTreeSkipList10_sound
              (ovPre := [false,false,false,false,true,false,true,false,true,false,false,true])
              hs1 9 (by decide) p13_b3_c1 hw (Or.inl rfl)
        exact outerTreeSkipList10_sound
          (ovPre := [false,false,false,false,true,false,true,false,true,false,false,true])
          hs2 9 (by decide) p13_b3_root hwalk (Or.inr hne)
      · unfold canonEndTrueNecklaces at hmem
        simp only [show ¬ (13 < 2) by decide, ↓reduceIte, List.mem_filter, List.mem_map] at hmem
        rcases hmem with ⟨⟨pre, hpre_gen, rfl⟩, hcanon⟩
        have hall12 : allBitVecs 12 5 [] (checkOvSkip10 [ov13Big1, ov13Big2, ov13Big3] 9) = true := by
          have h00001 := allBitVecs_step p13_s00001_0 p13_s00001_1
          have h0001 := allBitVecs_step (allBitVecs_step p13_s0001_00 p13_s0001_01)
            (allBitVecs_step p13_s0001_10 p13_s0001_11)
          have h0010 := allBitVecs_step (allBitVecs_step p13_s0010_00 p13_s0010_01)
            (allBitVecs_step p13_s0010_10 p13_s0010_11)
          have h0011 := allBitVecs_step p13_s0011_0 p13_s0011_1
          exact allBitVecs_step
            (allBitVecs_step
              (allBitVecs_step
                (allBitVecs_step (allBitVecs_step p13_s00000 h00001) h0001)
                (allBitVecs_step h0010 h0011))
              (allBitVecs_step p13_s010 p13_s011))
            (allBitVecs_step p13_s10 p13_s11)
        have hlen_cnt : ∀ n w (xs : List Bool), xs ∈ genBitVecs n w → xs.length = n ∧ xs.count true ≤ w := by
          intro n
          induction n with
          | zero => intro w xs h; simp [genBitVecs] at h; subst h; simp
          | succ n ih =>
            intro w xs h
            cases w with
            | zero =>
              simp only [genBitVecs, List.mem_map] at h
              rcases h with ⟨ys, hy, rfl⟩
              have ihy := ih 0 ys hy; simp [ihy.1, ihy.2]
            | succ w =>
              simp only [genBitVecs, List.mem_append, List.mem_map] at h
              rcases h with ⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩
              · have ihy := ih (w + 1) ys hy; simp [ihy.1, ihy.2]
              · have ihy := ih w ys hy; simp [ihy.1]; omega
        rcases hlen_cnt 12 5 pre hpre_gen with ⟨hplen, hpcnt⟩
        rw [← hplen] at hall12
        have hchk := allBitVecs_true_of_count pre 5 [] _ hpcnt hall12
        simp only [List.reverse_nil, List.nil_append, checkOvSkip10] at hchk
        have hnot_sk : ([ov13Big1, ov13Big2, ov13Big3].any (fun s => eqBoolList (pre ++ [true]) s)) = false := by
          rw [Bool.eq_false_iff]
          intro hany
          simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, eqBoolList_iff] at hany
          rcases hany with h1 | h2 | h3
          · exact hb1 h1
          · exact hb2 h2
          · exact hb3 h3
        simp only [hnot_sk, Bool.false_eq_true, ↓reduceIte, hcanon] at hchk
        exact outerTreeSkipList10_sound (by simp) 9 (by simp [outerRootState]) hchk hwalk (Or.inr hne)

theorem allBitVecs_empty_sound {p fuel : ℕ} (hp2 : 2 ≤ p)
    (hall : allBitVecs (p - 1) (p / 2 - 1) [] (checkOvSkip10 [] fuel) = true)
    {ov : List Bool} (hmem : ov ∈ canonEndTrueNecklaces p)
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState} (hne : cols ≠ [])
    (hwalk : ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd) :
    isOuterAnyHit 10 ov stEnd = false := by
  have hnot_lt2 : ¬ p < 2 := by omega
  unfold canonEndTrueNecklaces at hmem
  simp only [hnot_lt2, ↓reduceIte, List.mem_filter, List.mem_map] at hmem
  rcases hmem with ⟨⟨pre, hpre_gen, rfl⟩, hcanon⟩
  have hlen_cnt : ∀ n w (xs : List Bool), xs ∈ genBitVecs n w → xs.length = n ∧ xs.count true ≤ w := by
    intro n
    induction n with
    | zero => intro w xs h; simp [genBitVecs] at h; subst h; simp
    | succ n ih =>
      intro w xs h
      cases w with
      | zero =>
        simp only [genBitVecs, List.mem_map] at h
        rcases h with ⟨ys, hy, rfl⟩
        have ihy := ih 0 ys hy; simp [ihy.1, ihy.2]
      | succ w =>
        simp only [genBitVecs, List.mem_append, List.mem_map] at h
        rcases h with ⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩
        · have ihy := ih (w + 1) ys hy; simp [ihy.1, ihy.2]
        · have ihy := ih w ys hy; simp [ihy.1]; omega
  rcases hlen_cnt (p - 1) (p / 2 - 1) pre hpre_gen with ⟨hplen, hpcnt⟩
  rw [← hplen] at hall
  have hchk := allBitVecs_true_of_count pre (p / 2 - 1) [] _ hpcnt hall
  simp only [List.reverse_nil, List.nil_append, checkOvSkip10, List.any_nil, Bool.false_eq_true,
    ↓reduceIte, hcanon] at hchk
  exact outerTreeSkipList10_sound (by simp) fuel (by simp [outerRootState]) hchk hwalk (Or.inr hne)

/-- **Theorem 4A (`base10_no_krun_small_tree_periods`, `m1-report.md` §3) — 100% UNCONDITIONAL**:
For **EVERY** period `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`, **EVERY** run count `k ≥ 1`, **EVERY**
positive slope vector `(c_1, ..., c_k)`, **EVERY** `Δ ≥ 1`, and **ALL** finite blocks `A_0, ..., A_k`
of **arbitrary unbounded widths**, **NO** valid closed Base-10 `k`-run periodic template exists! -/
theorem base10_no_krun_small_tree_periods {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ)
    (hp_set : p ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10, 13} : Finset ℕ)) : False := by
  by_cases hp1 : p = 1
  · subst hp1
    exact base10_no_krun_period_1 hV hb10 hCl
  · have hp2 : 2 ≤ p := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_set
      rcases hp_set with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    let ov0 := (List.range p).map (fun t => T.overflowBit t == 1)
    have hlen0 : ov0.length = p := by simp [ov0]
    have hglob := global_growth_identity hV hCl
    have htrue : true ∈ ov0 := by
      by_contra hno
      have hall0 : ∀ t ∈ Finset.range p, T.overflowBit t = 0 := by
        intro t ht
        have ht_lt : t < p := Finset.mem_range.mp ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hglob.1 t ht_lt) with h0 | h1
        · exact h0
        · exfalso; apply hno; simp only [ov0, List.mem_map, List.mem_range]
          exact ⟨t, ht_lt, by simp [h1]⟩
      have hsum0 : ∑ t ∈ Finset.range p, T.overflowBit t = 0 := Finset.sum_eq_zero hall0
      have hpos : 1 ≤ T.k * Δ := Nat.mul_le_mul hV.2.1 hCl.2.1
      have := hglob.2.2.1; omega
    have hcnt_eq : ov0.count true = ∑ t ∈ Finset.range p, T.overflowBit t := by
      have haux : ∀ n ≤ p,
          ((List.range n).map (fun t => T.overflowBit t == 1)).count true =
            ∑ t ∈ Finset.range n, T.overflowBit t := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hle
          rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ,
            ih (by omega)]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hglob.1 n (by omega)) with h | h <;>
            simp [h]
      exact haux p (le_refl p)
    have h2le : 2 * ov0.count true ≤ p := by
      rw [hcnt_eq]; exact (base10_two_lambda_le_period hV hb10 hCl).1
    rcases exists_canonEndTrue_rotation hp2 hlen0 htrue h2le with ⟨rot, hrot_lt, hmem_neck⟩
    have hrot_eq : rotateList ov0 rot =
        (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1) := by
      apply List.ext_getElem (by rw [rotateList_length, hlen0]; simp)
      intro i hi1 _
      rw [getElem_rotateList ov0 (by omega) rot i hi1]
      simp [ov0, hlen0]
    have heven10 : Even T.b := by rw [hb10]; exact ⟨5, rfl⟩
    rcases outer_rotation_soundness hV hCl heven10 rot hrot_lt with ⟨cols, stEnd, hne_c, hwalk, hhit⟩
    rw [← hrot_eq, hb10] at hwalk hhit
    have hp27 := base10_outer_empty_p2_to_p7
    have hno_hit : isOuterAnyHit 10 (rotateList ov0 rot) stEnd = false := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_set
      rcases hp_set with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hp1 rfl).elim
      · exact allBitVecs_empty_sound hp2 hp27.1 hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 hp27.2.1 hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 hp27.2.2.1 hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 hp27.2.2.2.1 hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 hp27.2.2.2.2.1 hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 hp27.2.2.2.2.2 hmem_neck hne_c hwalk
      · exact base10_outer_empty_p9_all _ hmem_neck hne_c hwalk
      · exact allBitVecs_empty_sound hp2 base10_outer_empty_p10 hmem_neck hne_c hwalk
      · exact base10_outer_empty_p13_all _ hmem_neck hne_c hwalk
    rw [hhit] at hno_hit
    simp at hno_hit

/-- Pure-kernel exhaustion of ALL `21 / 22` non-`(01)^4` canonical necklaces at `p = 8` (`2Λ ≤ 8`):
every canonical end-`true` necklace at `p = 8` except `[false, true]^4` terminates at depth `< 13`
with `0` hits! -/
theorem base10_p8_non_alt01_checked :
    allBitVecs 7 3 [] (checkOvSkip10 [[false, true, false, true, false, true, false, true]] 13) =
      true := by
  decide

theorem base10_p8_non_alt01_outer_empty {ov : List Bool}
    (hmem : ov ∈ canonEndTrueNecklaces 8) (hnot_alt : isAlt01BoolList ov = false)
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState} (hne : cols ≠ [])
    (hwalk : ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd) :
    isOuterAnyHit 10 ov stEnd = false := by
  have hne_alt : ov ≠ [false, true, false, true, false, true, false, true] := by
    intro heq; rw [heq] at hnot_alt; simp [isAlt01BoolList] at hnot_alt
  unfold canonEndTrueNecklaces at hmem
  simp only [show ¬ (8 < 2) by decide, ↓reduceIte, List.mem_filter, List.mem_map] at hmem
  rcases hmem with ⟨⟨pre, hpre_gen, rfl⟩, hcanon⟩
  have hlen_cnt : ∀ n w (xs : List Bool), xs ∈ genBitVecs n w → xs.length = n ∧ xs.count true ≤ w := by
    intro n
    induction n with
    | zero => intro w xs h; simp [genBitVecs] at h; subst h; simp
    | succ n ih =>
      intro w xs h
      cases w with
      | zero =>
        simp only [genBitVecs, List.mem_map] at h
        rcases h with ⟨ys, hy, rfl⟩
        have ihy := ih 0 ys hy; simp [ihy.1, ihy.2]
      | succ w =>
        simp only [genBitVecs, List.mem_append, List.mem_map] at h
        rcases h with ⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩
        · have ihy := ih (w + 1) ys hy; simp [ihy.1, ihy.2]
        · have ihy := ih w ys hy; simp [ihy.1]; omega
  rcases hlen_cnt 7 3 pre hpre_gen with ⟨hplen, hpcnt⟩
  have hall := base10_p8_non_alt01_checked
  rw [← hplen] at hall
  have hchk := allBitVecs_true_of_count pre 3 [] _ hpcnt hall
  simp only [List.reverse_nil, List.nil_append, checkOvSkip10] at hchk
  have hnot_sk :
      ([[false, true, false, true, false, true, false, true]].any
        (fun s => eqBoolList (pre ++ [true]) s)) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    simp only [List.any_cons, List.any_nil, Bool.or_false, eqBoolList_iff] at hany
    exact hne_alt hany
  simp only [hnot_sk, Bool.false_eq_true, ↓reduceIte, hcanon] at hchk
  exact outerTreeSkipList10_sound (by simp) 13 (by simp [outerRootState]) hchk hwalk (Or.inr hne)

/-! ## 6. Base-10 `p = 11, 12` Outer Witnesses, Strict-Tree Junction Elimination, & Positive Controls -/

/-- Deterministic carry-guided single-column transition for fast kernel witness replay. -/
def stepDetPhase10 : List Bool → List PhaseSlot → ℕ → ℕ → List Bool →
    Option ((ℕ × ℕ) × List PhaseSlot)
  | [], [], hi, lo, [] => some ((hi, lo), [])
  | ov_t :: ovs, ph :: phs, hi, lo, cBit :: cBits =>
    let s := hi + lo
    let (aNext, loOut) := divMod10Match (s + ph.a)
    let cIn := if cBit then 1 else 0
    let (cOut, hiOut) := divMod10Match (s + cIn)
    if cOut == ph.c then
      let np := if ov_t then hiOut else 0
      let nextHi := if ov_t then ph.pBuf else hiOut
      match stepDetPhase10 ovs phs nextHi loOut cBits with
      | none => none
      | some (outPair, restPhs) => some (outPair, ⟨aNext, cIn, np⟩ :: restPhs)
    else none
  | _, _, _, _, _ => none

theorem stepDetPhase10_mem :
    ∀ (ov : List Bool) (phs : List PhaseSlot) (hi lo : ℕ) (cBits : List Bool)
      (outPair : ℕ × ℕ) (nextPhs : List PhaseSlot),
      stepDetPhase10 ov phs hi lo cBits = some (outPair, nextPhs) →
      (outPair, nextPhs) ∈ stepPhasesList 10 ov phs hi lo
  | [], [], hi, lo, [], outPair, nextPhs, h => by
    simp only [stepDetPhase10, Option.some.injEq] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp [stepPhasesList]
  | [], [], _, _, _ :: _, _, _, h => by simp [stepDetPhase10] at h
  | [], _ :: _, _, _, _, _, _, h => by simp [stepDetPhase10] at h
  | _ :: _, [], _, _, _, _, _, h => by simp [stepDetPhase10] at h
  | _ :: _, _ :: _, _, _, [], _, _, h => by simp [stepDetPhase10] at h
  | ov_t :: ovs, ph :: phs, hi, lo, cBit :: cBits, outPair, nextPhs, h => by
    simp only [stepDetPhase10, divMod10Match_eq] at h
    cases cBit with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hc : ((hi + lo + 0) / 10 == ph.c) = true
      · rw [hc] at h
        simp only [↓reduceIte] at h
        cases hrec : stepDetPhase10 ovs phs _ _ cBits with
        | none => rw [hrec] at h; cases h
        | some pair =>
          rcases pair with ⟨op, rp⟩
          rw [hrec, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp only [stepPhasesList, List.mem_append]
          left
          rw [hc]
          simp only [↓reduceIte, List.mem_map]
          exact ⟨(op, rp), stepDetPhase10_mem ovs phs _ _ cBits op rp hrec, rfl⟩
      · rw [Bool.eq_false_iff.mpr hc] at h; simp at h
    | true =>
      simp only [↓reduceIte] at h
      by_cases hc : ((hi + lo + 1) / 10 == ph.c) = true
      · rw [hc] at h
        simp only [↓reduceIte] at h
        cases hrec : stepDetPhase10 ovs phs _ _ cBits with
        | none => rw [hrec] at h; cases h
        | some pair =>
          rcases pair with ⟨op, rp⟩
          rw [hrec, Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp only [stepPhasesList, List.mem_append]
          right
          rw [hc]
          simp only [↓reduceIte, List.mem_map]
          exact ⟨(op, rp), stepDetPhase10_mem ovs phs _ _ cBits op rp hrec, rfl⟩
      · rw [Bool.eq_false_iff.mpr hc] at h; simp at h

/-- Tail-recursive verifier of a carry-guided `OuterAutomaton` witness walk. -/
def replayDetWitness10 (ov : List Bool) :
    Bool → List PhaseSlot → List ((ℕ × ℕ) × List Bool) → Bool
  | _, phs, [] => isOuterPropHit 10 ov phs
  | isRoot, phs, ((hi, lo), cBits) :: rest =>
    if (if isRoot then decide (1 ≤ hi) else true) && decide (hi < 10) && decide (lo < 10) then
      match stepDetPhase10 ov phs hi lo cBits with
      | none => false
      | some (outPair, nextPhs) =>
        if outPair.1 == hi && outPair.2 == lo then
          replayDetWitness10 ov false nextPhs rest
        else false
    else false

theorem replayDetWitness10_sound (ov : List Bool) :
    ∀ (steps : List ((ℕ × ℕ) × List Bool)) (isRoot : Bool) (phs : List PhaseSlot),
      replayDetWitness10 ov isRoot phs steps = true →
      ∃ stEnd : TransducerState,
        ValidOuterWalk 10 ov isRoot ⟨phs, []⟩ (steps.map Prod.fst) stEnd ∧
        isOuterPropHit 10 ov stEnd.phases = true
  | [], isRoot, phs, h => ⟨⟨phs, []⟩, .nil isRoot ⟨phs, []⟩, h⟩
  | ((hi, lo), cBits) :: rest, isRoot, phs, h => by
    simp only [replayDetWitness10] at h
    by_cases hc : ((if isRoot then decide (1 ≤ hi) else true) &&
        decide (hi < 10) && decide (lo < 10)) = true
    · rw [hc] at h
      simp only [↓reduceIte] at h
      cases hst : stepDetPhase10 ov phs hi lo cBits with
      | none => rw [hst] at h; cases h
      | some pair =>
        rcases pair with ⟨outPair, nextPhs⟩
        rw [hst] at h
        dsimp only at h
        by_cases hm : (outPair.1 == hi && outPair.2 == lo) = true
        · rw [hm] at h
          simp only [↓reduceIte] at h
          rcases replayDetWitness10_sound ov rest false nextPhs h with ⟨stEnd, hw_rest, hprop⟩
          have hstep : ⟨nextPhs, []⟩ ∈ outerStep 10 ov isRoot ⟨phs, []⟩ hi lo := by
            unfold outerStep
            rw [hc]
            simp only [↓reduceIte, List.mem_filterMap]
            exact ⟨(outPair, nextPhs), stepDetPhase10_mem ov phs hi lo cBits outPair nextPhs hst,
              by dsimp only; rw [hm]; simp⟩
          exact ⟨stEnd, .cons hstep hw_rest, hprop⟩
        · rw [Bool.eq_false_iff.mpr hm] at h; simp at h
    · rw [Bool.eq_false_iff.mpr hc] at h; simp at h

def base10P11DetWitness : List ((ℕ × ℕ) × List Bool) := [
  ((1, 0), [false,false,true,false,true,true,false,false,true,false,false]),
  ((0, 3), [false,true,true,false,false,false,true,false,true,false,false]),
  ((2, 5), [false,true,true,false,false,false,false,false,true,true,true]),
  ((6, 1), [false,true,false,false,true,false,false,true,false,true,false]),
  ((1, 4), [false,true,false,false,true,false,false,true,false,false,true]),
  ((4, 1), [false,true,true,false,false,false,true,true,true,false,false]),
  ((1, 6), [true,false,true,false,false,false,true,false,false,true,true]),
  ((6, 3), [true,false,true,false,false,false,true,false,true,true,false]),
  ((3, 9), [true,false,false,true,false,true,true,false,true,true,true]),
  ((9, 2), [false,false,true,false,true,true,true,true,false,true,false]),
  ((2, 1), [false,false,false,true,false,false,true,true,false,true,false]),
  ((0, 2), [false,true,false,true,false,true,true,false,true,true,true]),
  ((3, 3), [false,false,true,true,false,false,false,true,false,false,false]),
  ((3, 0), [true,true,false,false,false,true,true,true,false,false,false]),
  ((9, 6), [false,true,true,false,false,true,true,false,true,false,false]),
  ((5, 2), [false,false,true,false,false,true,false,true,true,false,false]),
  ((2, 0), [false,true,true,false,false,false,false,true,true,false,false]),
  ((0, 7), [true,false,false,true,true,false,true,true,false,true,false]),
  ((7, 4), [true,false,true,false,true,false,true,false,true,false,false]),
  ((4, 8), [true,false,false,true,true,false,false,false,true,true,false]),
  ((8, 3), [false,true,false,false,true,false,false,true,false,true,false]),
  ((3, 2), [false,false,true,true,true,false,true,false,true,true,true]),
  ((3, 1), [false,true,false,true,true,false,true,false,true,false,false]),
  ((1, 5), [true,false,true,true,true,false,true,false,false,true,true]),
  ((5, 9), [false,true,false,false,false,false,false,true,false,true,true]),
  ((0, 9), [false,true,false,false,false,true,true,true,false,true,true]),
  ((0, 9), [false,true,false,false,false,true,false,false,false,true,true]),
  ((0, 4), [false,true,false,false,false,true,false,true,true,false,false]),
  ((4, 0), [true,true,false,false,false,true,false,true,true,false,false])
]

def base10P12DetWitness : List ((ℕ × ℕ) × List Bool) := [
  ((1, 0), [false,true,false,false,false,true,false,false,false,true,false,false]),
  ((0, 5), [true,false,false,false,true,false,false,true,true,false,false,false]),
  ((4, 6), [true,false,true,false,true,false,true,false,true,false,false,false]),
  ((6, 6), [true,false,true,true,true,false,false,false,false,true,false,false]),
  ((6, 7), [true,false,false,false,true,false,false,false,false,true,true,true]),
  ((8, 2), [false,false,true,true,false,true,true,true,true,true,false,true]),
  ((3, 0), [false,true,true,false,false,false,true,true,false,false,false,true]),
  ((0, 7), [true,false,false,true,true,false,false,true,false,false,true,true]),
  ((7, 7), [true,false,false,true,false,true,false,true,true,false,false,true]),
  ((7, 4), [false,false,true,true,true,true,false,false,true,false,false,false]),
  ((3, 1), [false,false,false,true,true,true,false,true,true,false,false,false]),
  ((0, 2), [false,false,true,true,true,false,false,false,true,true,false,true]),
  ((3, 0), [true,true,false,false,false,false,false,true,true,true,false,true]),
  ((1, 8), [true,true,false,false,true,false,true,true,false,true,true,false]),
  ((7, 8), [false,true,true,false,true,false,true,false,true,false,true,false]),
  ((7, 0), [true,true,false,false,false,true,true,false,false,false,true,true]),
  ((1, 8), [true,true,false,false,false,true,true,true,false,false,true,false]),
  ((8, 7), [true,false,true,false,false,true,true,false,false,false,true,false]),
  ((6, 5), [true,true,false,false,false,false,true,false,false,false,false,true]),
  ((6, 8), [true,false,true,true,false,true,true,true,false,false,true,false]),
  ((8, 5), [true,false,true,true,true,false,true,false,false,false,false,true]),
  ((5, 8), [true,true,false,false,false,true,false,true,false,false,true,true]),
  ((9, 5), [false,true,false,false,true,true,true,false,false,true,false,true]),
  ((5, 0), [false,true,false,false,true,true,false,false,false,true,false,true]),
  ((0, 5), [true,false,true,false,false,true,true,false,false,true,true,true]),
  ((5, 7), [false,true,false,false,true,false,true,false,false,true,false,false]),
  ((6, 0), [true,true,false,false,true,false,true,false,false,false,false,false]),
  ((9, 6), [false,true,false,true,true,false,true,true,false,true,false,true]),
  ((6, 0), [false,true,true,false,true,false,false,false,false,true,false,false]),
  ((0, 7), [true,false,false,true,true,false,false,false,true,false,false,false]),
  ((6, 5), [true,false,true,false,true,false,false,false,false,true,true,false]),
  ((5, 7), [false,true,true,true,false,true,true,true,true,true,true,false]),
  ((7, 1), [false,false,true,true,false,true,true,true,false,true,false,true]),
  ((2, 2), [false,true,false,true,false,true,true,false,true,false,true,true]),
  ((3, 1), [true,true,false,true,false,false,false,false,true,false,false,true]),
  ((1, 8), [true,true,false,true,false,false,true,false,true,false,false,false]),
  ((7, 9), [false,true,true,true,false,true,false,false,true,false,false,false]),
  ((8, 0), [false,false,true,false,false,true,false,false,true,false,false,false]),
  ((0, 2), [true,false,false,false,true,false,false,false,true,true,false,false]),
  ((2, 8), [true,true,false,true,true,true,true,false,true,false,false,true]),
  ((9, 6), [true,false,true,true,false,true,false,true,false,true,false,false]),
  ((6, 7), [true,false,true,false,true,false,true,false,false,true,false,false]),
  ((6, 6), [true,false,true,false,true,false,false,false,true,false,false,true]),
  ((7, 5), [true,false,false,true,true,true,false,false,true,false,true,false]),
  ((5, 6), [true,false,true,false,true,true,false,true,true,false,true,false]),
  ((5, 7), [true,true,true,false,true,false,false,false,true,true,false,true]),
  ((8, 9), [false,true,false,false,false,false,true,true,true,true,false,true]),
  ((0, 4), [false,true,false,false,false,false,true,true,true,true,true,false]),
  ((4, 1), [false,false,true,true,true,false,false,false,true,true,false,true]),
  ((1, 3), [false,true,false,true,true,true,false,true,true,true,false,true]),
  ((4, 3), [false,false,true,false,true,false,true,true,true,true,false,false]),
  ((2, 0), [true,true,false,true,true,true,false,false,false,true,true,false]),
  ((9, 0), [true,true,false,true,false,true,false,false,true,false,true,false])
]

private theorem p11_p12_det_witnesses_bool :
    base10P11DetWitness.length = 29 ∧
    replayDetWitness10 base10P11Ov true (outerRootState base10P11Ov).phases
      base10P11DetWitness = true ∧
    base10P12DetWitness.length = 53 ∧
    replayDetWitness10 base10P12Ov true (outerRootState base10P12Ov).phases
      base10P12DetWitness = true := by
  decide

/-- **Kernel verification of the 29-column `p = 11` and 53-column `p = 12` Base-10 `OUTER_PROP`
witnesses (`base10_p11_p12_outer_witnesses_verified`)**: both paths induce genuine `ValidOuterWalk`s
from `outerRootState` to `isOuterPropHit 10 = true`! -/
theorem base10_p11_p12_outer_witnesses_verified :
    (∃ stEnd11,
      (base10P11DetWitness.map Prod.fst).length = 29 ∧
      ValidOuterWalk 10 base10P11Ov true (outerRootState base10P11Ov)
        (base10P11DetWitness.map Prod.fst) stEnd11 ∧
      isOuterPropHit 10 base10P11Ov stEnd11.phases = true) ∧
    (∃ stEnd12,
      (base10P12DetWitness.map Prod.fst).length = 53 ∧
      ValidOuterWalk 10 base10P12Ov true (outerRootState base10P12Ov)
        (base10P12DetWitness.map Prod.fst) stEnd12 ∧
      isOuterPropHit 10 base10P12Ov stEnd12.phases = true) := by
  rcases p11_p12_det_witnesses_bool with ⟨hl11, hr11, hl12, hr12⟩
  rcases replayDetWitness10_sound base10P11Ov base10P11DetWitness true _ hr11 with ⟨s11, hw11, hp11⟩
  rcases replayDetWitness10_sound base10P12Ov base10P12DetWitness true _ hr12 with ⟨s12, hw12, hp12⟩
  exact ⟨⟨s11, by simp [hl11], hw11, hp11⟩, ⟨s12, by simp [hl12], hw12, hp12⟩⟩

/-- Root-`hi0` slice helper for `dBuf = 1` end-`true` junction trees. -/
def jEndRootHi10 (ov aBits : List Bool) (fuel hi0 : ℕ) : Bool :=
  let aLast := if aBits.getLastD false then 1 else 0
  let u0 := 9 * aLast
  let v0 := 9 - u0
  let st := junctionRootState 10 ov aBits 1
  match st.phases.getLast? with
  | none => true
  | some phLast =>
    if Nat.beq phLast.pBuf u0 then
      allFin10 fun lo0 =>
        if Nat.beq hi0 u0 && Nat.beq lo0 v0 then true
        else
          (matchPhases10 u0 v0 ov st.phases hi0 lo0).all fun nextPhs =>
            junctionTreeEndTrueFast10 ov u0 v0 (fuel - 1) false nextPhs [(hi0, lo0)]
    else true

private theorem tj11_d0 :
    let aLast := if base10P11ABits.getLastD false then 1 else 0
    let u0 := 9 * aLast
    let v0 := 9 - u0
    junctionTreeEndTrueFast10 base10P11Ov u0 v0 2 true
      (junctionRootState 10 base10P11Ov base10P11ABits 0).phases [] = true := by decide

private theorem tj11_a : ([0, 1, 2] : List ℕ).all (jEndRootHi10 base10P11Ov base10P11ABits 5) = true := by decide
private theorem tj11_b : ([3, 4, 5] : List ℕ).all (jEndRootHi10 base10P11Ov base10P11ABits 5) = true := by decide
private theorem tj11_c : ([6, 7, 8, 9] : List ℕ).all (jEndRootHi10 base10P11Ov base10P11ABits 5) = true := by decide

private theorem tj12_d0 :
    (let aLast := if base10P12ABits_5a9.getLastD false then 1 else 0
     junctionTreeEndTrueFast10 base10P12Ov (9 * aLast) (9 - 9 * aLast) 2 true
       (junctionRootState 10 base10P12Ov base10P12ABits_5a9 0).phases [] = true) ∧
    (let aLast := if base10P12ABits_95a.getLastD false then 1 else 0
     junctionTreeEndTrueFast10 base10P12Ov (9 * aLast) (9 - 9 * aLast) 2 true
       (junctionRootState 10 base10P12Ov base10P12ABits_95a 0).phases [] = true) ∧
    (let aLast := if base10P12ABits_a95.getLastD false then 1 else 0
     junctionTreeEndTrueFast10 base10P12Ov (9 * aLast) (9 - 9 * aLast) 2 true
       (junctionRootState 10 base10P12Ov base10P12ABits_a95 0).phases [] = true) := by decide

private theorem tj12_5a9 : allFin10 (jEndRootHi10 base10P12Ov base10P12ABits_5a9 4) = true := by decide
private theorem tj12_95a : allFin10 (jEndRootHi10 base10P12Ov base10P12ABits_95a 4) = true := by decide
private theorem tj12_a95 : allFin10 (jEndRootHi10 base10P12Ov base10P12ABits_a95 4) = true := by decide

theorem jEndRootHi10_combine (ov aBits : List Bool) (fuel : ℕ) (hf : 1 ≤ fuel)
    (hall : allFin10 (jEndRootHi10 ov aBits fuel) = true) :
    let aLast := if aBits.getLastD false then 1 else 0
    let u0 := 9 * aLast
    let v0 := 9 - u0
    let st := junctionRootState 10 ov aBits 1
    junctionTreeEndTrueFast10 ov u0 v0 fuel true st.phases st.fifo = true := by
  intro aLast u0 v0 st
  cases fuel with
  | zero => omega
  | succ f =>
    have hfifo : st.fifo = [(u0, v0)] := rfl
    rw [hfifo]
    simp only [junctionTreeEndTrueFast10]
    cases hgl : st.phases.getLast? with
    | none => rfl
    | some phLast =>
      dsimp only
      by_cases hpb : Nat.beq phLast.pBuf u0 = true
      · rw [hpb]
        simp only [↓reduceIte]
        rw [allFin10_iff] at hall ⊢
        intro hi0 hhi
        have hh := hall hi0 hhi
        unfold jEndRootHi10 at hh
        dsimp only at hh
        rw [show (junctionRootState 10 ov aBits 1).phases.getLast? = some phLast from hgl] at hh
        dsimp only at hh
        rw [hpb] at hh
        simpa only [↓reduceIte, Nat.add_sub_cancel, Bool.true_and, List.nil_append] using hh
      · rw [Bool.eq_false_iff.mpr hpb]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- **Pure-Kernel Strict-Tree Verification (`base10_p11_p12_junction_trees_verified`)**.
Each tree starts with flag `true` at `junctionRootState 10 ov aBits d_buf`.
For `d_buf = 0` both periods use depth 2. For `d_buf = 1` the depths are 5 and 4.
- At period 11, rotating `0x47/0x665` by 7 list positions gives `0x470/0x65c`.
  The first pair cannot be `(9, 0)`.
- At period 12, rotating `0x111` and `0x5a9, 0x95a, 0xa95` by 9 list positions gives
  `0x888` and `0xd4a, 0xad4, 0x4ad`. The forbidden first pairs are respectively
  `(9, 0), (9, 0), (0, 9)`. -/
theorem base10_p11_p12_junction_trees_verified :
    (let aLast := if base10P11ABits.getLastD false then 1 else 0
     let st0 := junctionRootState 10 base10P11Ov base10P11ABits 0
     let st1 := junctionRootState 10 base10P11Ov base10P11ABits 1
     junctionTreeEndTrueFast10 base10P11Ov (9 * aLast) (9 - 9 * aLast) 2 true st0.phases st0.fifo = true ∧
     junctionTreeEndTrueFast10 base10P11Ov (9 * aLast) (9 - 9 * aLast) 5 true st1.phases st1.fifo = true) ∧
    (∀ aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool)),
      let aLast := if aBits.getLastD false then 1 else 0
      let st0 := junctionRootState 10 base10P12Ov aBits 0
      let st1 := junctionRootState 10 base10P12Ov aBits 1
      junctionTreeEndTrueFast10 base10P12Ov (9 * aLast) (9 - 9 * aLast) 2 true st0.phases st0.fifo = true ∧
      junctionTreeEndTrueFast10 base10P12Ov (9 * aLast) (9 - 9 * aLast) 4 true st1.phases st1.fifo = true) := by
  refine ⟨⟨tj11_d0, ?_⟩, ?_⟩
  · apply jEndRootHi10_combine base10P11Ov base10P11ABits 5 (by decide)
    rw [allFin10_iff]
    intro hi0 hhi
    have ha := List.all_eq_true.mp tj11_a
    have hb := List.all_eq_true.mp tj11_b
    have hc := List.all_eq_true.mp tj11_c
    interval_cases hi0
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact hb 3 (by decide)
    · exact hb 4 (by decide)
    · exact hb 5 (by decide)
    · exact hc 6 (by decide)
    · exact hc 7 (by decide)
    · exact hc 8 (by decide)
    · exact hc 9 (by decide)
  · intro aBits hmem
    rcases List.mem_cons.mp hmem with rfl | hm1
    · exact ⟨tj12_d0.1, jEndRootHi10_combine _ _ 4 (by decide) tj12_5a9⟩
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · exact ⟨tj12_d0.2.1, jEndRootHi10_combine _ _ 4 (by decide) tj12_95a⟩
      · simp only [List.mem_singleton] at hm2; subst hm2
        exact ⟨tj12_d0.2.2, jEndRootHi10_combine _ _ 4 (by decide) tj12_a95⟩

/-- Exact slope-decomposition lemma (`m1-report.md` §3 Step 3) for `p = 11, Λ = 4`:
every `k`-run template (`k ≥ 1`) with `(∑_{j=1}^k c_j) * Δ = 4` (`c_j ≥ 1, Δ ≥ 1`) has `k ≤ 4`,
and whenever `k ≥ 3` OR (`k = 2` and `c_1 ≠ c_2`), `min(c_1, c_k) * Δ = 1`! -/
theorem slope_budget_p11_lambda4 {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    {slope : Fin k → ℕ} (hsl : ∀ j, 1 ≤ slope j)
    (hsum : (∑ j : Fin k, slope j) * Δ = 4) :
    k ≤ 4 ∧
    ((3 ≤ k ∨ (k = 2 ∧ slope ⟨0, hk⟩ ≠ slope ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)) →
      min (slope ⟨0, hk⟩) (slope ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) * Δ = 1) := by
  have hk_le_sum : k ≤ ∑ j : Fin k, slope j := by
    calc
      k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, slope j := Finset.sum_le_sum (fun j _ => hsl j)
  have hkΔ : k * Δ ≤ 4 := by
    rw [← hsum]
    exact Nat.mul_le_mul_right Δ hk_le_sum
  have hk4 : k ≤ 4 := by
    have := Nat.mul_le_mul_left k hΔ
    omega
  refine ⟨hk4, fun hcases => ?_⟩
  have hΔ_div : Δ = 1 ∨ Δ = 2 ∨ Δ = 4 := by
    have h4 : Δ ≤ 4 := by
      have : 1 * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ hk
      omega
    interval_cases Δ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have : (∑ j : Fin k, slope j) * 3 = 4 := hsum
      omega
    · exact Or.inr (Or.inr rfl)
  rcases hcases with hk3 | ⟨rfl, hne⟩
  · have hΔ1 : Δ = 1 := by
      rcases hΔ_div with rfl | rfl | rfl <;> omega
    subst hΔ1
    simp only [Nat.mul_one] at hsum ⊢
    have hk34 : k = 3 ∨ k = 4 := by omega
    rcases hk34 with rfl | rfl
    · simp only [Fin.sum_univ_three] at hsum
      have h0 := hsl 0; have h1 := hsl 1; have h2 := hsl 2
      change min (slope 0) (slope 2) = 1
      omega
    · have hsum4 : slope 0 + slope 1 + slope 2 + slope 3 = 4 := by
        simpa [Fin.sum_univ_four, Nat.add_assoc] using hsum
      have h0 := hsl 0; have h1 := hsl 1; have h2 := hsl 2; have h3 := hsl 3
      change min (slope 0) (slope 3) = 1
      omega
  · have h0_eq : slope ⟨0, by omega⟩ = slope 0 := rfl
    have h1_eq : slope ⟨2 - 1, by omega⟩ = slope 1 := rfl
    rw [h0_eq, h1_eq] at hne ⊢
    have h0 := hsl 0; have h1 := hsl 1
    have hΔ1 : Δ = 1 := by
      rcases hΔ_div with rfl | rfl | rfl
      · rfl
      · have hsum2 : (slope 0 + slope 1) * 2 = 4 := by simpa [Fin.sum_univ_two] using hsum
        exfalso; apply hne; omega
      · exfalso; omega
    subst hΔ1
    have hsum2 : slope 0 + slope 1 = 4 := by simpa [Fin.sum_univ_two] using hsum
    simp only [Nat.mul_one]
    omega

/-- Exact slope-decomposition lemma (`m1-report.md` §3 Step 3 & Shadow `as4` Catch #3) for
`p = 12, Λ = 3`:
every `k`-run template (`k ≥ 1`) with `(∑_{j=1}^k c_j) * Δ = 3` (`c_j ≥ 1, Δ ≥ 1`) satisfies:
- `k ≤ 3` (`k ≥ 4` is arithmetically impossible!),
- `k = 2` with symmetric slopes `c_1 = c_2` is arithmetically impossible (`2 c_1 Δ = 3`!),
- whenever `k ≥ 2`, `Δ = 1` and `min(c_1, c_k) * Δ = 1`! -/
theorem slope_budget_p12_lambda3 {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 1 ≤ Δ)
    {slope : Fin k → ℕ} (hsl : ∀ j, 1 ≤ slope j)
    (hsum : (∑ j : Fin k, slope j) * Δ = 3) :
    k ≤ 3 ∧
    ¬ (k = 2 ∧ slope ⟨0, hk⟩ = slope ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ∧
    (2 ≤ k → Δ = 1 ∧ min (slope ⟨0, hk⟩) (slope ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) * Δ = 1) := by
  have hk_le_sum : k ≤ ∑ j : Fin k, slope j := by
    calc
      k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, slope j := Finset.sum_le_sum (fun j _ => hsl j)
  have hkΔ : k * Δ ≤ 3 := by
    rw [← hsum]
    exact Nat.mul_le_mul_right Δ hk_le_sum
  have hk3 : k ≤ 3 := by
    have := Nat.mul_le_mul_left k hΔ
    omega
  refine ⟨hk3, ?_, ?_⟩
  · rintro ⟨rfl, heq⟩
    have h0_eq : slope ⟨0, by omega⟩ = slope 0 := rfl
    have h1_eq : slope ⟨2 - 1, by omega⟩ = slope 1 := rfl
    rw [h0_eq, h1_eq] at heq
    have hsum2 : (slope 0 + slope 1) * Δ = 3 := by simpa [Fin.sum_univ_two] using hsum
    have h2 : (2 * slope 0) * Δ = 3 := by
      have : slope 0 + slope 1 = 2 * slope 0 := by omega
      rwa [this] at hsum2
    have hdiv : 2 ∣ 3 := ⟨slope 0 * Δ, by rw [← h2]; ring⟩
    omega
  · intro hk2
    have hΔ1 : Δ = 1 := by
      have : 2 * Δ ≤ k * Δ := Nat.mul_le_mul_right Δ hk2
      omega
    subst hΔ1
    refine ⟨rfl, ?_⟩
    simp only [Nat.mul_one] at hsum ⊢
    have hk23 : k = 2 ∨ k = 3 := by omega
    rcases hk23 with rfl | rfl
    · have h0_eq : slope ⟨0, by omega⟩ = slope 0 := rfl
      have h1_eq : slope ⟨2 - 1, by omega⟩ = slope 1 := rfl
      rw [h0_eq, h1_eq]
      have hsum2 : slope 0 + slope 1 = 3 := by simpa [Fin.sum_univ_two] using hsum
      have h0 := hsl 0; have h1 := hsl 1
      omega
    · have h0_eq : slope ⟨0, by omega⟩ = slope 0 := rfl
      have h2_eq : slope ⟨3 - 1, by omega⟩ = slope 2 := rfl
      rw [h0_eq, h2_eq]
      have hsum3 : slope 0 + slope 1 + slope 2 = 3 := by
        simpa [Fin.sum_univ_three, Nat.add_assoc] using hsum
      have h0 := hsl 0; have h1 := hsl 1; have h2 := hsl 2
      omega

/-! ### Positive Calibration Controls (`m1-report.md` §5.1 & Shadow `as4` §1) -/

theorem coRefineFuel_eq :
    ∀ (fuel : ℕ) (xs ys : List Seg),
      xs.length + ys.length ≤ fuel →
      coRefineFuel fuel xs ys = coRefine xs ys
  | 0, xs, ys, h => by
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    subst hx; subst hy; simp [coRefineFuel, coRefine]
  | _ + 1, [], _, _ => by simp [coRefineFuel, coRefine]
  | _ + 1, _ :: _, [], _ => by simp [coRefineFuel, coRefine]
  | fuel + 1, x :: xs, y :: ys, h => by
    rw [coRefine.eq_def]
    simp only [coRefineFuel, List.length_cons] at h ⊢
    have hb1 : (Nat.beq x.slope y.slope && (x.const == y.const)) =
        decide (x.slope = y.slope ∧ x.const = y.const) := by
      rw [Bool.decide_and]
      have h1 : Nat.beq x.slope y.slope = decide (x.slope = y.slope) := by
        by_cases hs : x.slope = y.slope
        · simp [hs]
        · simp [hs, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hs)]
      have h2 : (x.const == y.const) = decide (x.const = y.const) := by
        by_cases hc : x.const = y.const <;> simp [hc]
      rw [h1, h2]
    have hb2 : (decide (x.slope < y.slope) ||
        (Nat.beq x.slope y.slope && decide (x.const < y.const))) =
        decide (x.slope < y.slope ∨ (x.slope = y.slope ∧ x.const < y.const)) := by
      rw [Bool.decide_or, Bool.decide_and]
      have h1 : Nat.beq x.slope y.slope = decide (x.slope = y.slope) := by
        by_cases hs : x.slope = y.slope
        · simp [hs]
        · simp [hs, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hs)]
      rw [h1]
    rw [hb1, hb2]
    by_cases c1 : x.slope = y.slope ∧ x.const = y.const
    · rw [decide_eq_true c1]
      simp only [eq_true c1, ↓reduceIte]
      exact congrArg _ (coRefineFuel_eq fuel xs ys (by omega))
    · rw [decide_eq_false c1]
      simp only [Bool.false_eq_true, eq_false c1, ↓reduceIte]
      by_cases c2 : x.slope < y.slope ∨ (x.slope = y.slope ∧ x.const < y.const)
      · rw [decide_eq_true c2]
        simp only [eq_true c2, ↓reduceIte]
        exact congrArg _ (coRefineFuel_eq fuel xs _ (by simp; omega))
      · rw [decide_eq_false c2]
        simp only [Bool.false_eq_true, eq_false c2, ↓reduceIte]
        exact congrArg _ (coRefineFuel_eq fuel _ ys (by simp; omega))

private theorem insertSegB_eq (s : Seg) (ss : List Seg) : insertSegB s ss = insertSeg s ss := by
  have hb0 : (Nat.beq s.slope 0 && decide (s.const ≤ 0)) = decide (s.slope = 0 ∧ s.const ≤ 0) := by
    rw [Bool.decide_and]
    have h1 : Nat.beq s.slope 0 = decide (s.slope = 0) := by
      by_cases hs : s.slope = 0
      · simp [hs]
      · simp [hs, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hs)]
    rw [h1]
  cases ss with
  | nil =>
    simp only [insertSegB, insertSeg, hb0]
    by_cases c : s.slope = 0 ∧ s.const ≤ 0 <;> simp [c]
  | cons t ts =>
    simp only [insertSegB, insertSeg, hb0]
    by_cases c : s.slope = 0 ∧ s.const ≤ 0
    · simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases cd : s.digit = t.digit
      · simp [cd]
      · have hbf : Nat.beq s.digit t.digit = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp cd)
        simp [cd, hbf]

theorem coalesceSegsB_eq : ∀ ss : List Seg, coalesceSegsB ss = coalesceSegs ss
  | [] => rfl
  | s :: ss => by simp only [coalesceSegsB, coalesceSegs, coalesceSegsB_eq ss, insertSegB_eq]

private theorem symAddOneB_eq (b : ℕ) (p : PairedSeg) (c : ℕ) :
    symAddOneB b p c = symAddOne b p c := by
  unfold symAddOneB symAddOne
  dsimp only
  by_cases c1 : p.dLo + p.dHi = b - 1
  · simp [c1]
  · have hbf : Nat.beq (p.dLo + p.dHi) (b - 1) = false :=
      Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp c1)
    simp only [c1, hbf, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : p.dLo + p.dHi < b - 1 <;> simp [c2]

theorem symAddPairedB_eq (b : ℕ) :
    ∀ (ps : List PairedSeg) (c : ℕ), symAddPairedB b ps c = symAddPaired b ps c
  | [], _ => rfl
  | p :: ps, c => by
    simp only [symAddPairedB, symAddPaired, symAddOneB_eq, symAddPairedB_eq b ps]

def eqSeg (x y : Seg) : Bool :=
  Nat.beq x.digit y.digit && Nat.beq x.slope y.slope && (x.const == y.const)

def eqSegList : List Seg → List Seg → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqSeg x y && eqSegList xs ys
  | _, _ => false

private theorem eqSeg_iff {x y : Seg} : eqSeg x y = true ↔ x = y := by
  unfold eqSeg
  rcases x with ⟨xd, xs, xc⟩
  rcases y with ⟨yd, ys, yc⟩
  simp [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, and_assoc]

theorem eqSegList_iff : ∀ {xs ys : List Seg}, eqSegList xs ys = true ↔ xs = ys
  | [], [] => by simp [eqSegList]
  | [], _ :: _ => by simp [eqSegList]
  | _ :: _, [] => by simp [eqSegList]
  | x :: xs, y :: ys => by
    simp [eqSegList, Bool.and_eq_true, eqSeg_iff, eqSegList_iff]

theorem symWordIterFast_eq (b : ℕ) :
    ∀ (t : ℕ) (W : List Seg), symWordIterFast b t W = symWordIter b t W
  | 0, _ => rfl
  | t + 1, W => by
    simp only [symWordIterFast, symWordIter, symRevAddStep, symRevAddRaw,
      coalesceSegsB_eq, symAddPairedB_eq]
    rw [coRefineFuel_eq (2 * W.length) W.reverse W (by simp; omega)]
    have htop :
        (if Nat.beq (symAddPaired b (coRefine W.reverse W) 0).2 0 then ([] : List Seg)
         else [⟨1, 0, 1⟩]) =
        (if (symAddPaired b (coRefine W.reverse W) 0).2 = 0 then [] else [⟨1, 0, 1⟩]) := by
      by_cases hz : (symAddPaired b (coRefine W.reverse W) 0).2 = 0
      · simp [hz]
      · have hbf : Nat.beq (symAddPaired b (coRefine W.reverse W) 0).2 0 = false :=
          Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hz)
        simp [hz, hbf]
    rw [htop]
    exact symWordIterFast_eq b t _

/-- **David Seal's (1996) Base-4 `CYCLE2` 1-run family** (`m1-report.md` §5.1 Plant #6):
`W_{b=4}(m) = (2133010213211 1^m 1113213003312)_4`, two fixed 13-digit blocks separated by a run
of `m` ones (`26 + m` digits), closes symbolically in `p = 6` reverse-and-add steps with parameter
growth `Δ = 3`! -/
def seal1996Base4Segs : List Seg :=
  coalesceSegs
    (blockToSegs [2, 1, 3, 3, 0, 1, 0, 2, 1, 3, 2, 1, 1] ++
     [⟨1, 1, 0⟩] ++
     blockToSegs [1, 1, 1, 3, 2, 1, 3, 0, 0, 3, 3, 1, 2])

theorem seal_1996_base4_cycle2_verified :
    symWordIter 4 6 seal1996Base4Segs = shiftSegs seal1996Base4Segs 3 := by
  have hinit : seal1996Base4Segs =
      coalesceSegsB
        (blockToSegs [2, 1, 3, 3, 0, 1, 0, 2, 1, 3, 2, 1, 1] ++
         [⟨1, 1, 0⟩] ++
         blockToSegs [1, 1, 1, 3, 2, 1, 3, 0, 0, 3, 3, 1, 2]) :=
    (coalesceSegsB_eq _).symm
  rw [← symWordIterFast_eq, hinit, ← eqSegList_iff]
  decide

/-- **Duncan / Sprague Base-2 2-run Lychrel family**:
`W_{b=2}(m) = (10 1^m 01 0^m)_2` closes symbolically in `p = 4` steps with `Δ = 1`! -/
def duncanBase2Segs : List Seg :=
  coalesceSegs
    (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩])

theorem duncan_base2_tworun_verified :
    symWordIter 2 4 duncanBase2Segs = shiftSegs duncanBase2Segs 1 := by
  have hinit : duncanBase2Segs =
      coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
    (coalesceSegsB_eq _).symm
  rw [← symWordIterFast_eq, hinit, ← eqSegList_iff]
  decide

/-- **Shadow `as4` Base-2 2-growing-run zero-drift inner-shield family** (`report.md` Blind Corner #2,
with stationary inner shield runs `0^4, 1^4`):
`W_{2,A}(m) = (10 1^{m+1} 01 0^4 10 1^4 01 0^{m+2})_2` closes symbolically in `p = 4` steps with
`Δ = 1`! -/
def as4Base2FourRunZeroDriftSegs : List Seg :=
  coalesceSegs
    (blockToSegs [1, 0] ++
     [⟨1, 1, 1⟩] ++
     blockToSegs [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1] ++
     [⟨0, 1, 2⟩])

theorem as4_base2_fourrun_zerodrift_verified :
    symWordIter 2 4 as4Base2FourRunZeroDriftSegs =
      shiftSegs as4Base2FourRunZeroDriftSegs 1 := by
  have hinit : as4Base2FourRunZeroDriftSegs =
      coalesceSegsB
        (blockToSegs [1, 0] ++
         [⟨1, 1, 1⟩] ++
         blockToSegs [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1] ++
         [⟨0, 1, 2⟩]) :=
    (coalesceSegsB_eq _).symm
  rw [← symWordIterFast_eq, hinit, ← eqSegList_iff]
  decide

/-! ## 7. Master `1 ≤ p ≤ 15` All-Width Base-10 `k`-Run No-Go Theorem -/

/-- Apply `slope_budget_p11_lambda4` to reduce the multi-run and asymmetric two-run
cases to buffer one. The strict tree rules out length ≥ 5 from
`junctionRootState 10 base10P11Ov base10P11ABits 1` (`0x470/0x65c`)
with root flag `true` and first pair `(9, 0)` forbidden. -/
theorem base10_p11_0x665_no_junction_walk {T : KRunTemplate} {Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes 11 Δ)
    (hΛ : ∑ t ∈ Finset.range 11, T.overflowBit t = 4)
    (hmulti : 3 ≤ T.k ∨ (T.k = 2 ∧ T.slope ⟨0, hV.2.1⟩ ≠ T.slope ⟨T.k - 1, by have := hV.2.1; omega⟩))
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState}
    (hlen5 : 5 ≤ cols.length)
    (hwalk : ValidJunctionWalk 10 base10P11Ov
      (9 * (if base10P11ABits.getLastD false then 1 else 0))
      (9 - 9 * (if base10P11ABits.getLastD false then 1 else 0))
      true
      (junctionRootState 10 base10P11Ov base10P11ABits
        (min (T.slope ⟨0, hV.2.1⟩) (T.slope ⟨T.k - 1, by have := hV.2.1; omega⟩) * Δ))
      cols stEnd) : False := by
  have hglob := (global_growth_identity hV hCl).2.1
  rw [hΛ] at hglob
  have hdbuf := (slope_budget_p11_lambda4 hV.2.1 hCl.2.1 hV.2.2.2.2.1 hglob.symm).2 hmulti
  rw [hdbuf] at hwalk
  have htree := base10_p11_p12_junction_trees_verified.1.2
  have hlt := junctionTreeEndTrueFast10_no_long_walk
    (ovPre := [false,false,false,false,true,true,true,false,false,false])
    5 (by decide) htree hwalk
  omega

/-- Apply `slope_budget_p12_lambda3` to reduce the cases with at least two runs
to buffer one. The strict trees rule out length ≥ 4 from
`junctionRootState 10 base10P12Ov aBits 1` with root flag `true`. For overflow `0x888`
and carries `0xd4a, 0xad4, 0x4ad` the forbidden first pairs are `(9, 0), (9, 0), (0, 9)`
respectively. -/
theorem base10_p12_streams_no_junction_walk {T : KRunTemplate} {Δ : ℕ} {aBits : List Bool}
    (hV : T.Valid) (hCl : T.Closes 12 Δ)
    (hΛ : ∑ t ∈ Finset.range 12, T.overflowBit t = 3)
    (hk2 : 2 ≤ T.k)
    (haBits : aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool)))
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState}
    (hlen4 : 4 ≤ cols.length)
    (hwalk : ValidJunctionWalk 10 base10P12Ov
      (9 * (if aBits.getLastD false then 1 else 0))
      (9 - 9 * (if aBits.getLastD false then 1 else 0))
      true
      (junctionRootState 10 base10P12Ov aBits
        (min (T.slope ⟨0, hV.2.1⟩) (T.slope ⟨T.k - 1, by have := hV.2.1; omega⟩) * Δ))
      cols stEnd) : False := by
  have hglob := (global_growth_identity hV hCl).2.1
  rw [hΛ] at hglob
  have hdbuf := ((slope_budget_p12_lambda3 hV.2.1 hCl.2.1 hV.2.2.2.2.1 hglob.symm).2.2 hk2).2
  rw [hdbuf] at hwalk
  have htree := (base10_p11_p12_junction_trees_verified.2 aBits haBits).2
  have hlen_phs : (junctionRootState 10 base10P12Ov aBits 1).phases.length = 12 := by
    rcases List.mem_cons.mp haBits with rfl | hm1
    · decide
    · rcases List.mem_cons.mp hm1 with rfl | hm2
      · decide
      · simp only [List.mem_singleton] at hm2; subst hm2; decide
  have hlt := junctionTreeEndTrueFast10_no_long_walk
    (ovPre := [false,false,false,true,false,false,false,true,false,false,false])
    4 hlen_phs htree hwalk
  omega

/-! ## 8. Junction Soundness at Periods 11 and 12, Center Soundness at Period 11 and Master `1 ≤ p ≤ 15` No-Go -/

private theorem evalSegs_slope_zero :
    ∀ {L : List Seg}, (∀ s ∈ L, s.slope = 0) →
      ∀ m₁ m₂ : ℕ, evalSegs L m₁ = evalSegs L m₂
  | [], _, _, _ => rfl
  | s :: ss, h0, m₁, m₂ => by
    have hs0 : s.slope = 0 := h0 s (List.mem_cons_self ..)
    have hse : s.eval m₁ = s.eval m₂ := by simp [Seg.eval, Seg.lenInt, hs0]
    simp only [evalSegs, hse,
      evalSegs_slope_zero (fun x hx => h0 x (List.mem_cons_of_mem s hx)) m₁ m₂]

private theorem wordThresh_append (xs ys : List Seg) :
    wordThresh (xs ++ ys) = max (wordThresh xs) (wordThresh ys) := by
  induction xs with
  | nil => simp [wordThresh]
  | cons s ss ih => simp only [List.cons_append, wordThresh, ih]; omega

private theorem wordThresh_reverse (W : List Seg) :
    wordThresh W.reverse = wordThresh W := by
  induction W with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.reverse_cons, wordThresh_append, wordThresh, ih]
    omega

private theorem leadConstBound_prefix_zero :
    ∀ {pre rest : List Seg} {sL : Seg},
      (∀ s ∈ pre, s.slope = 0) →
      0 < sL.slope →
      leadConstBound (pre ++ sL :: rest) = (evalSegs pre 0).length
  | [], _, sL, _, hpos => by simp [leadConstBound, hpos, evalSegs]
  | s :: ss, rest, sL, hpre, hpos => by
    have hs0 : s.slope = 0 := hpre s (List.mem_cons_self ..)
    have hnot : ¬ (0 < s.slope) := by omega
    have hse : (s.eval 0).length = s.const.toNat := by simp [Seg.eval, Seg.lenInt, hs0]
    have ih := leadConstBound_prefix_zero (rest := rest)
      (fun x hx => hpre x (List.mem_cons_of_mem s hx)) hpos
    simp only [List.cons_append, leadConstBound, hnot, ↓reduceIte, evalSegs,
      List.length_append, hse, ih]

private theorem firstGrow_prefix_zero :
    ∀ {pre rest : List Seg} {sL : Seg},
      (∀ s ∈ pre, s.slope = 0) →
      0 < sL.slope →
      firstGrow (pre ++ sL :: rest) = some sL.digit
  | [], _, sL, _, hpos => by simp [firstGrow, hpos]
  | s :: ss, rest, sL, hpre, hpos => by
    have hs0 : s.slope = 0 := hpre s (List.mem_cons_self ..)
    have hnot : ¬ (0 < s.slope) := by omega
    simp only [List.cons_append, firstGrow, hnot, ↓reduceIte]
    exact firstGrow_prefix_zero (fun x hx => hpre x (List.mem_cons_of_mem s hx)) hpos

private theorem totalSlope_eq_zero_iff :
    ∀ {L : List Seg}, totalSlope L = 0 ↔ ∀ s ∈ L, s.slope = 0
  | [] => ⟨fun _ _ h => by simp at h, fun _ => rfl⟩
  | s :: ss => by
    have ih := @totalSlope_eq_zero_iff ss
    constructor
    · intro h x hx
      simp only [totalSlope] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact ih.mp (by omega) x hx'
    · intro h
      simp only [totalSlope]
      have hs : s.slope = 0 := h s (List.mem_cons_self ..)
      have hss : totalSlope ss = 0 := ih.mpr (fun x hx => h x (List.mem_cons_of_mem s hx))
      omega

private theorem split_first_grow :
    ∀ {W : List Seg}, 0 < totalSlope W →
      ∃ (pre tail : List Seg) (sL : Seg),
        W = pre ++ sL :: tail ∧ (∀ s ∈ pre, s.slope = 0) ∧ 0 < sL.slope
  | [], hsl => by simp [totalSlope] at hsl
  | s :: ss, hsl => by
    by_cases hpos : 0 < s.slope
    · exact ⟨[], ss, s, rfl, fun _ h => by simp at h, hpos⟩
    · have hs0 : s.slope = 0 := by omega
      have hsl' : 0 < totalSlope ss := by simp [totalSlope, hs0] at hsl; exact hsl
      rcases split_first_grow hsl' with ⟨pre, tail, sL, heq, hpre, hsL⟩
      refine ⟨s :: pre, tail, sL, by simp [heq], ?_, hsL⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hs0
      · exact hpre x hx'

private theorem canonical_split_outer_runs {W : List Seg}
    (hsl : 0 < totalSlope W) (hne_fg : firstGrow W ≠ lastGrow W) :
    ∃ (pre mid suf : List Seg) (sL sR : Seg),
      W = pre ++ [sL] ++ mid ++ [sR] ++ suf ∧
      (∀ s ∈ pre, s.slope = 0) ∧
      (∀ s ∈ suf, s.slope = 0) ∧
      0 < sL.slope ∧ 0 < sR.slope ∧
      firstGrow W = some sL.digit ∧
      lastGrow W = some sR.digit ∧
      totalSlope W = sL.slope + totalSlope mid + sR.slope := by
  rcases split_first_grow hsl with ⟨pre, tail, sL, hW, hpre, hsL⟩
  have hfg : firstGrow W = some sL.digit := by
    rw [hW]; exact firstGrow_prefix_zero hpre hsL
  have htail_pos : 0 < totalSlope tail := by
    by_contra h0
    have htz : totalSlope tail = 0 := by omega
    have htail0 : ∀ s ∈ tail, s.slope = 0 := totalSlope_eq_zero_iff.mp htz
    have hlg : lastGrow W = some sL.digit := by
      unfold lastGrow
      have hWr : W.reverse = tail.reverse ++ sL :: pre.reverse := by
        rw [hW]
        simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [hWr]
      exact firstGrow_prefix_zero (fun x hx => htail0 x (List.mem_reverse.mp hx)) hsL
    exact hne_fg (hfg.trans hlg.symm)
  have htr_pos : 0 < totalSlope tail.reverse := by rw [totalSlope_reverse]; exact htail_pos
  rcases split_first_grow htr_pos with ⟨sufRev, midRev, sR, htr, hsufRev, hsR⟩
  let mid := midRev.reverse
  let suf := sufRev.reverse
  have htail_eq : tail = mid ++ [sR] ++ suf := by
    have hr := congrArg List.reverse htr
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons] at hr
    exact hr
  have hW_full : W = pre ++ [sL] ++ mid ++ [sR] ++ suf := by
    rw [hW, htail_eq]
    simp [List.append_assoc]
  have hsuf : ∀ s ∈ suf, s.slope = 0 := fun x hx => hsufRev x (List.mem_reverse.mp hx)
  have hlg : lastGrow W = some sR.digit := by
    unfold lastGrow
    have hWr : W.reverse = suf.reverse ++ sR :: (mid.reverse ++ [sL] ++ pre.reverse) := by
      rw [hW_full]; simp
    rw [hWr]
    exact firstGrow_prefix_zero (fun x hx => hsuf x (List.mem_reverse.mp hx)) hsR
  have hts_pre : totalSlope pre = 0 := totalSlope_eq_zero_iff.mpr hpre
  have hts_suf : totalSlope suf = 0 := totalSlope_eq_zero_iff.mpr hsuf
  have hts_W : totalSlope W = sL.slope + totalSlope mid + sR.slope := by
    rw [hW_full]
    simp only [totalSlope_append, totalSlope, hts_pre, hts_suf]
    omega
  exact ⟨pre, mid, suf, sL, sR, hW_full, hpre, hsuf, hsL, hsR, hfg, hlg, hts_W⟩

private theorem adjDistinct_append_right :
    ∀ {xs ys : List Seg}, AdjDistinct (xs ++ ys) → AdjDistinct ys
  | [], _, h => h
  | [_], [], _ => trivial
  | [_], _ :: _, h => h.2
  | _ :: x2 :: xs, ys, h => adjDistinct_append_right (xs := x2 :: xs) (ys := ys) h.2

private theorem adjDistinct_append_singleton :
    ∀ {xs : List Seg} {a b : Seg},
      AdjDistinct (xs ++ [a]) → a.digit ≠ b.digit → AdjDistinct (xs ++ [a, b])
  | [], _, _, _, hne => ⟨hne, trivial⟩
  | [_], _, _, h, hne => ⟨h.1, ⟨hne, trivial⟩⟩
  | _ :: x2 :: xs, a, b, h, hne =>
    ⟨h.1, adjDistinct_append_singleton (xs := x2 :: xs) (a := a) (b := b) h.2 hne⟩

private theorem adjDistinct_reverse :
    ∀ {W : List Seg}, AdjDistinct W → AdjDistinct W.reverse
  | [] => fun _ => trivial
  | [_] => fun _ => trivial
  | s :: t :: ts => fun ⟨hne, hrest⟩ => by
    have ih := adjDistinct_reverse hrest
    have htr : (t :: ts).reverse = ts.reverse ++ [t] := List.reverse_cons
    have hsr : (s :: t :: ts).reverse = ts.reverse ++ [t, s] := by
      simp [List.reverse_cons, List.append_assoc]
    rw [htr] at ih
    rw [hsr]
    exact adjDistinct_append_singleton ih hne.symm

private theorem evalSegs_after_first_grow_ne {b m : ℕ} {pre tail : List Seg} {sL : Seg}
    (hcan : IsCanonicalWord b (pre ++ [sL] ++ tail))
    (htail : tail ≠ [])
    (hm : wordThresh (pre ++ [sL] ++ tail) ≤ m) :
    let idx := (evalSegs pre m).length + (sL.lenInt m).toNat
    idx < (evalSegs (pre ++ [sL] ++ tail) m).length ∧
    (evalSegs (pre ++ [sL] ++ tail) m).getD idx 0 ≠ sL.digit := by
  rcases List.exists_cons_of_ne_nil htail with ⟨t, ts, rfl⟩
  have hadj : AdjDistinct (sL :: t :: ts) := by
    have h1 : pre ++ [sL] ++ (t :: ts) = pre ++ (sL :: t :: ts) := by simp [List.append_assoc]
    rw [h1] at hcan
    exact adjDistinct_append_right hcan.2
  have hne : sL.digit ≠ t.digit := hadj.1
  have ht_wf : t.WellFormed b := hcan.1 t (by simp)
  have ht_th : t.thresh ≤ m := by simp only [wordThresh_append, wordThresh] at hm; omega
  have ht_len : 1 ≤ t.lenInt m := (ht_wf.lenInt_ge_of_thresh ht_th).1
  have ht_pos : 1 ≤ (t.lenInt m).toNat := by omega
  have heval : evalSegs (pre ++ [sL] ++ (t :: ts)) m =
      (evalSegs pre m ++ sL.eval m) ++ (t.eval m ++ evalSegs ts m) := by
    simp [evalSegs_append, evalSegs, List.append_assoc]
  have hplen : (evalSegs pre m ++ sL.eval m).length =
      (evalSegs pre m).length + (sL.lenInt m).toNat := by simp [Seg.eval]
  have htlen_pos : 0 < (t.eval m ++ evalSegs ts m).length := by
    simp only [List.length_append, Seg.eval, List.length_replicate]; omega
  intro idx
  have hidx_lt : idx < (evalSegs (pre ++ [sL] ++ (t :: ts)) m).length := by
    rw [heval, List.length_append, hplen]; dsimp only [idx]; omega
  refine ⟨hidx_lt, ?_⟩
  rw [getD_eq_getElem_of_lt _ _ hidx_lt]
  have hval : (evalSegs (pre ++ [sL] ++ (t :: ts)) m)[idx]'hidx_lt = t.digit := by
    refine (getElem_of_eq (hy := by rw [← heval]; exact hidx_lt) heval).trans ?_
    rw [List.getElem_append_right (by rw [hplen])]
    have hsub0 : idx - (evalSegs pre m ++ sL.eval m).length = 0 := by rw [hplen]; omega
    refine (getElem_of_idx_eq (hk := htlen_pos) hsub0).trans ?_
    rw [List.getElem_append_left (by simp [Seg.eval]; omega)]
    simp [Seg.eval]
  rw [hval]
  exact hne.symm

private theorem evalSegs_prefix_run_digit {m d : ℕ} {pre tail : List Seg} {sL : Seg}
    (hlo : (evalSegs pre m).length ≤ d)
    (hhi : d < (evalSegs pre m).length + (sL.lenInt m).toNat) :
    (evalSegs (pre ++ [sL] ++ tail) m).getD d 0 = sL.digit := by
  have heval : evalSegs (pre ++ [sL] ++ tail) m =
      evalSegs pre m ++ (sL.eval m ++ evalSegs tail m) := by
    simp [evalSegs_append, evalSegs, List.append_assoc]
  have hd_lt : d < (evalSegs (pre ++ [sL] ++ tail) m).length := by
    rw [heval, List.length_append, List.length_append, Seg.eval, List.length_replicate]
    omega
  rw [getD_eq_getElem_of_lt _ _ hd_lt]
  refine (getElem_of_eq (hy := by rw [← heval]; exact hd_lt) heval).trans ?_
  rw [List.getElem_append_right hlo, List.getElem_append_left (by simp [Seg.eval]; omega)]
  simp [Seg.eval]

private theorem seg_lenInt_add_toNat (s : Seg) {m Δ : ℕ} (hnn : 0 ≤ s.lenInt m) :
    (s.lenInt (m + Δ)).toNat = (s.lenInt m).toNat + s.slope * Δ := by
  have h1 : s.lenInt (m + Δ) = s.lenInt m + ((s.slope * Δ : ℕ) : ℤ) := by
    simp only [Seg.lenInt, Nat.cast_add, Nat.cast_mul]; ring
  rw [h1]
  omega

private theorem outer_run_shift_match {b m J d : ℕ} {pre tail : List Seg} {sL : Seg}
    (hwf : ∀ s ∈ pre ++ [sL] ++ tail, s.WellFormed b)
    (hpre : ∀ s ∈ pre, s.slope = 0)
    (hsL_sl : sL.slope = 1)
    (htail_pos : 0 < totalSlope tail)
    (hm : wordThresh (pre ++ [sL] ++ tail) + (J + 1) ≤ m)
    (hd_lo : (evalSegs pre m).length ≤ d)
    (hd_hi : d < (evalSegs pre m).length + (sL.lenInt m).toNat + J) :
    (evalSegs (pre ++ [sL] ++ tail) (m + 1)).getD (d + 1) 0 =
      (evalSegs (pre ++ [sL] ++ tail) m).getD d 0 := by
  have hsL_wf : sL.WellFormed b := hwf sL (by simp)
  have hsL_th : sL.thresh ≤ m := by simp only [wordThresh_append, wordThresh] at hm; omega
  have hsL_nn : 0 ≤ sL.lenInt m := by have := (hsL_wf.lenInt_ge_of_thresh hsL_th).1; omega
  have hL1_succ : (sL.lenInt (m + 1)).toNat = (sL.lenInt m).toNat + 1 := by
    have h := seg_lenInt_add_toNat sL (Δ := 1) hsL_nn
    simpa [hsL_sl] using h
  have hpre_eq : evalSegs pre (m + 1) = evalSegs pre m := evalSegs_slope_zero hpre (m + 1) m
  by_cases hlt : d < (evalSegs pre m).length + (sL.lenInt m).toNat
  · rw [evalSegs_prefix_run_digit hd_lo hlt,
      evalSegs_prefix_run_digit (by rw [hpre_eq]; omega) (by rw [hpre_eq, hL1_succ]; omega)]
  · have hge : (evalSegs pre m).length + (sL.lenInt m).toNat ≤ d := by omega
    have htail_wf : ∀ s ∈ tail, s.WellFormed b := fun s hs => hwf s (by simp [hs])
    have htail_th : wordThresh tail + (J + 1) ≤ m := by
      simp only [wordThresh_append, wordThresh] at hm; omega
    have hstab := take_evalSegs_stabilizes_and_band (W := tail)
      (K := leadConstBound tail) (R := J + 1)
      htail_wf htail_pos (le_refl _) (by omega)
      (m₁ := m + 1) (m₂ := m) (by omega) (by omega)
    have hstab_m := take_evalSegs_stabilizes_and_band (W := tail)
      (K := leadConstBound tail) (R := J + 1)
      htail_wf htail_pos (le_refl _) (by omega)
      (m₁ := m) (m₂ := m) (by omega) (by omega)
    let r := d - ((evalSegs pre m).length + (sL.lenInt m).toNat)
    have hr_lt : r < leadConstBound tail + (J + 1) := by omega
    have hr_lt_m : r < (evalSegs tail m).length := by have := hstab_m.2.1; omega
    have hr_lt_m1 : r < (evalSegs tail (m + 1)).length := by have := hstab.2.1; omega
    have htail_r : (evalSegs tail (m + 1))[r]'hr_lt_m1 = (evalSegs tail m)[r]'hr_lt_m := by
      have hg := getElem_of_eq (i := r)
        (hx := by simp; omega) (hy := by simp; omega) hstab.1
      simpa only [List.getElem_take] using hg
    have hev_m : evalSegs (pre ++ [sL] ++ tail) m =
        (evalSegs pre m ++ sL.eval m) ++ evalSegs tail m := by
      simp [evalSegs_append, evalSegs, List.append_assoc]
    have hev_m1 : evalSegs (pre ++ [sL] ++ tail) (m + 1) =
        (evalSegs pre (m + 1) ++ sL.eval (m + 1)) ++ evalSegs tail (m + 1) := by
      simp [evalSegs_append, evalSegs, List.append_assoc]
    have hplen_m : (evalSegs pre m ++ sL.eval m).length =
        (evalSegs pre m).length + (sL.lenInt m).toNat := by simp [Seg.eval]
    have hplen_m1 : (evalSegs pre (m + 1) ++ sL.eval (m + 1)).length =
        (evalSegs pre m).length + (sL.lenInt m).toNat + 1 := by
      simp [Seg.eval, hpre_eq, hL1_succ, Nat.add_assoc]
    have hd_lt_m : d < (evalSegs (pre ++ [sL] ++ tail) m).length := by
      rw [hev_m, List.length_append, hplen_m]; omega
    have hd1_lt_m1 : d + 1 < (evalSegs (pre ++ [sL] ++ tail) (m + 1)).length := by
      rw [hev_m1, List.length_append, hplen_m1]; omega
    rw [getD_eq_getElem_of_lt _ _ hd1_lt_m1, getD_eq_getElem_of_lt _ _ hd_lt_m]
    have h1 : (evalSegs (pre ++ [sL] ++ tail) (m + 1))[d + 1]'hd1_lt_m1 =
        (evalSegs tail (m + 1))[r]'hr_lt_m1 := by
      refine (getElem_of_eq (hy := by rw [← hev_m1]; exact hd1_lt_m1) hev_m1).trans ?_
      rw [List.getElem_append_right (by rw [hplen_m1]; omega)]
      exact getElem_of_idx_eq (hk := hr_lt_m1) (by rw [hplen_m1]; dsimp only [r]; omega)
    have h0 : (evalSegs (pre ++ [sL] ++ tail) m)[d]'hd_lt_m = (evalSegs tail m)[r]'hr_lt_m := by
      refine (getElem_of_eq (hy := by rw [← hev_m]; exact hd_lt_m) hev_m).trans ?_
      rw [List.getElem_append_right (by rw [hplen_m]; omega)]
      exact getElem_of_idx_eq (hk := hr_lt_m) (by rw [hplen_m])
    exact h1.trans (htail_r.trans h0.symm)

private theorem sym_two_run_shift_match {b m Δ : ℕ} {pre mid suf : List Seg} {sL sR : Seg}
    (hwf : ∀ s ∈ pre ++ [sL] ++ mid ++ [sR] ++ suf, s.WellFormed b)
    (hpre : ∀ s ∈ pre, s.slope = 0)
    (hmid : ∀ s ∈ mid, s.slope = 0)
    (hsuf : ∀ s ∈ suf, s.slope = 0)
    (hsL_Δ : sL.slope * Δ = 2)
    (hsR_Δ : sR.slope * Δ = 2)
    (hm : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) ≤ m) :
    let W := pre ++ [sL] ++ mid ++ [sR] ++ suf
    (evalSegs W (m + Δ)).length = (evalSegs W m).length + 4 ∧
    ∀ d, (evalSegs pre m).length ≤ d →
      d < (evalSegs pre m).length + (sL.lenInt m).toNat + (evalSegs mid m).length + (sR.lenInt m).toNat →
      (evalSegs W (m + Δ)).getD (d + 2) 0 = (evalSegs W m).getD d 0 := by
  intro W
  have hsL_wf : sL.WellFormed b := hwf sL (by simp)
  have hsR_wf : sR.WellFormed b := hwf sR (by simp)
  have hsL_th : sL.thresh ≤ m := by simp only [wordThresh_append, wordThresh] at hm; omega
  have hsR_th : sR.thresh ≤ m := by simp only [wordThresh_append, wordThresh] at hm; omega
  have hsL_nn : 0 ≤ sL.lenInt m := by have := (hsL_wf.lenInt_ge_of_thresh hsL_th).1; omega
  have hsR_nn : 0 ≤ sR.lenInt m := by have := (hsR_wf.lenInt_ge_of_thresh hsR_th).1; omega
  have hL1 : (sL.lenInt (m + Δ)).toNat = (sL.lenInt m).toNat + 2 := by
    rw [seg_lenInt_add_toNat sL hsL_nn, hsL_Δ]
  have hL2 : (sR.lenInt (m + Δ)).toNat = (sR.lenInt m).toNat + 2 := by
    rw [seg_lenInt_add_toNat sR hsR_nn, hsR_Δ]
  have hpre_eq : evalSegs pre (m + Δ) = evalSegs pre m := evalSegs_slope_zero hpre (m + Δ) m
  have hmid_eq : evalSegs mid (m + Δ) = evalSegs mid m := evalSegs_slope_zero hmid (m + Δ) m
  have hsuf_eq : evalSegs suf (m + Δ) = evalSegs suf m := evalSegs_slope_zero hsuf (m + Δ) m
  let Core := sL.eval m ++ evalSegs mid m ++ sR.eval m
  have hCore_len : Core.length =
      (sL.lenInt m).toNat + (evalSegs mid m).length + (sR.lenInt m).toNat := by
    simp only [Core, Seg.eval, List.length_append, List.length_replicate]
  have hWm : evalSegs W m = evalSegs pre m ++ (Core ++ evalSegs suf m) := by
    simp [W, Core, evalSegs_append, evalSegs, List.append_assoc]
  have hWmd : evalSegs W (m + Δ) =
      (evalSegs pre m ++ List.replicate 2 sL.digit) ++
        (Core ++ (List.replicate 2 sR.digit ++ evalSegs suf m)) := by
    have hsL_ev : sL.eval (m + Δ) = List.replicate 2 sL.digit ++ sL.eval m := by
      unfold Seg.eval
      rw [hL1, Nat.add_comm, List.replicate_add]
    have hsR_ev : sR.eval (m + Δ) = sR.eval m ++ List.replicate 2 sR.digit := by
      unfold Seg.eval
      rw [hL2, List.replicate_add]
    simp [W, Core, evalSegs_append, evalSegs, hpre_eq, hmid_eq, hsuf_eq,
      hsL_ev, hsR_ev, List.append_assoc]
  refine ⟨?_, ?_⟩
  · rw [hWm, hWmd]
    simp only [List.length_append, List.length_replicate]
    omega
  · intro d hlo hhi
    have hd_lt : d < (evalSegs W m).length := by
      rw [hWm, List.length_append, List.length_append, hCore_len]; omega
    have hd2_lt : d + 2 < (evalSegs W (m + Δ)).length := by
      rw [hWmd]; simp only [List.length_append, List.length_replicate, hCore_len]; omega
    have hpref2_len : (evalSegs pre m ++ List.replicate 2 sL.digit).length =
        (evalSegs pre m).length + 2 := by simp
    have hr_lt : d - (evalSegs pre m).length < Core.length := by rw [hCore_len]; omega
    rw [getD_eq_getElem_of_lt _ _ hd2_lt, getD_eq_getElem_of_lt _ _ hd_lt]
    have h1 : (evalSegs W (m + Δ))[d + 2]'hd2_lt = Core[d - (evalSegs pre m).length]'hr_lt := by
      refine (getElem_of_eq (hy := by rw [← hWmd]; exact hd2_lt) hWmd).trans ?_
      rw [List.getElem_append_right (by rw [hpref2_len]; omega)]
      have hsub : d + 2 - (evalSegs pre m ++ List.replicate 2 sL.digit).length =
          d - (evalSegs pre m).length := by rw [hpref2_len]; omega
      refine (getElem_of_idx_eq (hk := by simp; omega) hsub).trans ?_
      rw [List.getElem_append_left hr_lt]
    have h0 : (evalSegs W m)[d]'hd_lt = Core[d - (evalSegs pre m).length]'hr_lt := by
      refine (getElem_of_eq (hy := by rw [← hWm]; exact hd_lt) hWm).trans ?_
      rw [List.getElem_append_right hlo, List.getElem_append_left hr_lt]
    exact h1.trans h0.symm

private def midSlice (X : List ℕ) (d : ℕ) : List ℕ :=
  (X.drop d).take (X.length - 2 * d)

private theorem split_midSlice (X : List ℕ) {d : ℕ} (hd : 2 * d ≤ X.length) :
    X = X.take d ++ midSlice X d ++ (X.reverse.take d).reverse := by
  have hlen_m : (midSlice X d).length = X.length - 2 * d := by
    simp only [midSlice, List.length_take, List.length_drop]; omega
  have hlen_t : (X.take d).length = d := by simp; omega
  have hlen_r : (X.reverse.take d).reverse.length = d := by simp; omega
  apply List.ext_getElem
  · simp only [List.length_append, hlen_t, hlen_m, hlen_r]; omega
  · intro i hi1 _
    by_cases h1 : i < d
    · rw [List.getElem_append_left (by simp [hlen_t, hlen_m]; omega),
        List.getElem_append_left (by rw [hlen_t]; exact h1), List.getElem_take]
    · by_cases h2 : i < X.length - d
      · rw [List.getElem_append_left (by simp [hlen_t, hlen_m]; omega),
          List.getElem_append_right (by rw [hlen_t]; omega)]
        simp only [midSlice, List.getElem_take, List.getElem_drop, hlen_t]
        congr 1; omega
      · rw [List.getElem_append_right (by simp [hlen_t, hlen_m]; omega)]
        simp only [List.getElem_reverse, List.getElem_take, List.length_take,
          List.length_reverse, List.length_append, hlen_t, hlen_m]
        congr 1; omega

private theorem midSlice_revAddWord (b : ℕ) {X : List ℕ}
    {d : ℕ} (hd : 2 * d ≤ X.length) :
    let res := addLSBAux b (midSlice X d).reverse (midSlice X d) (carryAt b X.reverse X 0 d)
    res.2 = msbCarry b X d ∧
    (stepOverflow b X = 0 → midSlice (revAddWord b X) d = res.1.reverse) ∧
    (stepOverflow b X = 1 → midSlice (revAddWord b X) d = (revAddWord b X).getD d 0 :: res.1.reverse) := by
  have hlen_m : (midSlice X d).length = X.length - 2 * d := by
    simp only [midSlice, List.length_take, List.length_drop]; omega
  have hlen_t : (X.take d).length = d := by simp; omega
  have hX_sp : X = (X.take d ++ midSlice X d) ++ (X.reverse.take d).reverse := split_midSlice X hd
  have hXr_sp : X.reverse = (X.reverse.take d ++ (midSlice X d).reverse) ++ (X.take d).reverse := by
    conv_lhs => rw [hX_sp]
    simp [List.reverse_append, List.append_assoc]
  have hX_tk : X.take (X.length - d) = X.take d ++ midSlice X d := by
    conv_lhs => rw [hX_sp]
    rw [List.take_append_of_le_length (by simp [hlen_t, hlen_m]; omega),
      List.take_of_length_le (by simp [hlen_t, hlen_m]; omega)]
  have hXr_tk : X.reverse.take (X.length - d) = X.reverse.take d ++ (midSlice X d).reverse := by
    conv_lhs => rw [hXr_sp]
    rw [List.take_append_of_le_length (by simp [hlen_m]; omega),
      List.take_of_length_le (by simp [hlen_m]; omega)]
  let r₁ := addLSBAux b (X.reverse.take d) (X.take d) 0
  let r₂ := addLSBAux b (midSlice X d).reverse (midSlice X d) r₁.2
  let r₃ := addLSBAux b (X.take d).reverse (X.reverse.take d).reverse r₂.2
  have hr1_len : r₁.1.length = d := by
    rw [addLSBAux_length b _ _ 0 (by simp), List.length_take, List.length_reverse]; omega
  have hr2_len : r₂.1.length = X.length - 2 * d := by
    rw [addLSBAux_length b _ _ r₁.2 (by simp), List.length_reverse, hlen_m]
  have hr3_len : r₃.1.length = d := by
    rw [addLSBAux_length b _ _ r₂.2 (by simp), List.length_reverse, hlen_t]
  have hr2_c : r₂.2 = msbCarry b X d := by
    unfold msbCarry carryAt
    rw [hXr_tk, hX_tk, addLSBAux_append b (X.reverse.take d) (X.take d)
      (midSlice X d).reverse (midSlice X d) 0 (by simp)]
  have hadd_full : addLSBAux b X.reverse X 0 = (r₁.1 ++ r₂.1 ++ r₃.1, r₃.2) := by
    have hstep := addLSBAux_append b (X.reverse.take d ++ (midSlice X d).reverse)
      (X.take d ++ midSlice X d) (X.take d).reverse (X.reverse.take d).reverse 0
      (by simp [hlen_m])
    have hstep1 := addLSBAux_append b (X.reverse.take d) (X.take d)
      (midSlice X d).reverse (midSlice X d) 0 (by simp)
    rw [← hXr_sp, ← hX_sp] at hstep
    dsimp only at hstep
    rw [hstep1] at hstep
    exact hstep
  have hr3_ov : r₃.2 = stepOverflow b X := (congrArg Prod.snd hadd_full).symm
  have hr1r_len : r₁.1.reverse.length = d := by simp [hr1_len]
  have hr2r_len : r₂.1.reverse.length = X.length - 2 * d := by simp [hr2_len]
  have hr3r_len : r₃.1.reverse.length = d := by simp [hr3_len]
  refine ⟨hr2_c, ?_, ?_⟩
  · intro hov0
    change midSlice (revAddWord b X) d = r₂.1.reverse
    have hw : revAddWord b X = r₃.1.reverse ++ (r₂.1.reverse ++ r₁.1.reverse) := by
      unfold revAddWord
      rw [hadd_full, hr3_ov, hov0]
      simp [finishMSB, List.reverse_append, List.append_assoc]
    have hw_len : (revAddWord b X).length = X.length := by
      rw [hw]; simp only [List.length_append, hr3r_len, hr2r_len, hr1r_len]; omega
    apply List.ext_getElem
    · rw [hr2r_len]
      simp only [midSlice, List.length_take, List.length_drop, hw_len]
      omega
    · intro i _ hi2
      simp only [midSlice, List.getElem_take, List.getElem_drop]
      have hi_bd : i < X.length - 2 * d := hr2r_len ▸ hi2
      refine (getElem_of_eq (hy := by rw [← hw, hw_len]; omega) hw).trans ?_
      rw [List.getElem_append_right (by rw [hr3r_len]; omega),
        List.getElem_append_left (by rw [hr3r_len, hr2r_len]; omega)]
      exact getElem_of_idx_eq (hk := hi2) (by rw [hr3r_len]; omega)
  · intro hov1
    change midSlice (revAddWord b X) d = (revAddWord b X).getD d 0 :: r₂.1.reverse
    have hw : revAddWord b X = 1 :: (r₃.1.reverse ++ (r₂.1.reverse ++ r₁.1.reverse)) := by
      unfold revAddWord
      rw [hadd_full, hr3_ov, hov1]
      simp [finishMSB, List.reverse_append, List.append_assoc]
    have hw_len : (revAddWord b X).length = X.length + 1 := by
      rw [hw]; simp only [List.length_cons, List.length_append, hr3r_len, hr2r_len, hr1r_len]; omega
    apply List.ext_getElem
    · rw [List.length_cons, hr2r_len]
      simp only [midSlice, List.length_take, List.length_drop, hw_len]
      omega
    · intro i _ hi2
      cases i with
      | zero =>
        simp only [midSlice, List.getElem_take, List.getElem_drop, Nat.add_zero,
          List.getElem_cons_zero]
        rw [getD_eq_getElem_of_lt _ _ (by rw [hw_len]; omega)]
      | succ i' =>
        simp only [midSlice, List.getElem_take, List.getElem_drop, List.getElem_cons_succ]
        have hi'_lt : i' < r₂.1.reverse.length := by simp only [List.length_cons] at hi2; omega
        have hi'_bd : i' < X.length - 2 * d := hr2r_len ▸ hi'_lt
        refine (getElem_of_eq (hy := by rw [← hw, hw_len]; omega) hw).trans ?_
        have hadd : d + (i' + 1) = (d + i') + 1 := by omega
        have hk : (d + i') + 1 < (1 :: (r₃.1.reverse ++ (r₂.1.reverse ++ r₁.1.reverse))).length := by
          simp only [List.length_cons, List.length_append, hr3r_len, hr2r_len, hr1r_len]
          omega
        refine (getElem_of_idx_eq (hk := hk) hadd).trans ?_
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hr3r_len]; omega),
          List.getElem_append_left (by rw [hr3r_len, hr2r_len]; omega)]
        exact getElem_of_idx_eq (hk := hi'_lt) (by rw [hr3r_len]; omega)

private theorem stepCenterPhases_traj (b : ℕ) {W : ℕ → List ℕ} :
    ∀ (ts : List ℕ) (d : ℕ),
      (∀ t ∈ ts, ValidMSB b (W t) ∧ 2 * d ≤ (W t).length ∧ W (t + 1) = revAddWord b (W t)) →
      2 ≤ b →
      ∀ (t0 : ℕ) (hne : ts ≠ []),
        ts.head? = some t0 →
        (∀ (i : ℕ) (hi : i + 1 < ts.length), ts[i + 1]'hi = ts[i]'(Nat.lt_of_succ_lt hi) + 1) →
        let tLast := ts.getLast hne
        let ovs := ts.map (fun t => stepOverflow b (W t) == 1)
        let phs := ts.map fun t =>
          (⟨carryAt b (W t).reverse (W t) 0 d,
            msbCarry b (W t) d,
            if stepOverflow b (W t) == 1 then (W (t + 1)).getD d 0 else 0⟩ : PhaseSlot)
        stepCenterPhases b ovs phs (midSlice (W t0) d) = some (midSlice (W (tLast + 1)) d)
  | [], _, _, _, _, hne, _, _ => (hne rfl).elim
  | [t], d, hW, hb, t0, _, hhead, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hWt := hW t (List.mem_singleton_self t)
    have hmid := midSlice_revAddWord b hWt.2.1
    have hov_le : stepOverflow b (W t) ≤ 1 := stepOverflow_le_one hb hWt.1.2.1
    simp only [List.map_singleton, List.getLast_singleton, stepCenterPhases]
    have hcb : ((addLSBAux b (midSlice (W t) d).reverse (midSlice (W t) d)
        (carryAt b (W t).reverse (W t) 0 d)).2 == msbCarry b (W t) d) = true :=
      beq_iff_eq.mpr hmid.1
    simp only [hcb, ↓reduceIte, Option.some.injEq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
    · have hbf : (stepOverflow b (W t) == 1) = false := by simp [hov0]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hWt.2.2]
      exact (hmid.2.1 hov0).symm
    · have hbt : (stepOverflow b (W t) == 1) = true := by simp [hov1]
      simp only [hbt, ↓reduceIte]
      rw [hWt.2.2]
      exact (hmid.2.2 hov1).symm
  | t :: t1 :: rest, d, hW, hb, t0, _, hhead, hconsec => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have ht1_eq : t1 = t + 1 := hconsec 0 (by simp)
    subst ht1_eq
    have hWt := hW t (List.mem_cons_self ..)
    have hmid := midSlice_revAddWord b hWt.2.1
    have hov_le : stepOverflow b (W t) ≤ 1 := stepOverflow_le_one hb hWt.1.2.1
    have ih := stepCenterPhases_traj b ((t + 1) :: rest) d
      (fun q hq => hW q (List.mem_cons_of_mem t hq)) hb (t + 1) (by simp) rfl
      (fun i hi => hconsec (i + 1) (by simpa using hi))
    simp only [List.map_cons, stepCenterPhases]
    have hcb : ((addLSBAux b (midSlice (W t) d).reverse (midSlice (W t) d)
        (carryAt b (W t).reverse (W t) 0 d)).2 == msbCarry b (W t) d) = true :=
      beq_iff_eq.mpr hmid.1
    simp only [hcb, ↓reduceIte]
    have hnxt : (if stepOverflow b (W t) == 1 then
        (if stepOverflow b (W t) == 1 then (W (t + 1)).getD d 0 else 0) ::
          (addLSBAux b (midSlice (W t) d).reverse (midSlice (W t) d)
            (carryAt b (W t).reverse (W t) 0 d)).1.reverse
      else
        (addLSBAux b (midSlice (W t) d).reverse (midSlice (W t) d)
          (carryAt b (W t).reverse (W t) 0 d)).1.reverse) = midSlice (W (t + 1)) d := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hov_le with hov0 | hov1
      · have hbf : (stepOverflow b (W t) == 1) = false := by simp [hov0]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        rw [hWt.2.2]
        exact (hmid.2.1 hov0).symm
      · have hbt : (stepOverflow b (W t) == 1) = true := by simp [hov1]
        simp only [hbt, ↓reduceIte]
        rw [hWt.2.2]
        exact (hmid.2.2 hov1).symm
    rw [hnxt]
    exact ih

private theorem strip_root_self_loops {b u0 v0 : ℕ} {ov : List Bool} {root : TransducerState}
    (hself : junctionStep b ov u0 v0 false root u0 v0 = [root]) :
    ∀ {cols : List (ℕ × ℕ)} {stEnd : TransducerState},
      ValidJunctionWalk b ov u0 v0 false root cols stEnd →
      ∃ cols', ValidJunctionWalk b ov u0 v0 true root cols' stEnd
  | [], _, .nil _ _ => ⟨[], .nil true root⟩
  | col :: rest, _, .cons hstep hrest => by
    by_cases hcol : col.1 = u0 ∧ col.2 = v0
    · rw [hcol.1, hcol.2, hself, List.mem_singleton] at hstep
      rw [hstep] at hrest
      exact strip_root_self_loops hself hrest
    · have heq : junctionStep b ov u0 v0 true root col.1 col.2 =
          junctionStep b ov u0 v0 false root col.1 col.2 := by
        unfold junctionStep
        have hne : (true && (col.1 == u0) && (col.2 == v0)) = false := by
          cases h1 : (col.1 == u0) <;> cases h2 : (col.2 == v0)
          · rfl
          · rfl
          · rfl
          · exfalso; exact hcol ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
        rw [hne]
        rfl
      rw [← heq] at hstep
      exact ⟨col :: rest, .cons hstep hrest⟩

private theorem p11_root_props :
    let phs := (junctionRootState 10 base10P11Ov base10P11ABits 0).phases
    phs.length = 11 ∧
    (phs.getD 0 ⟨0, 0, 0⟩).a ≠ (phs.getD 0 ⟨0, 0, 0⟩).c ∧
    (phs.getD 10 ⟨0, 0, 0⟩).a = 1 ∧
    stepPhasesList 10 base10P11Ov phs 9 0 = [((9, 0), phs)] ∧
    (junctionRootState 10 base10P11Ov base10P11ABits 1).fifo = [(9, 0)] ∧
    (junctionRootState 10 base10P11Ov base10P11ABits 2).fifo = [(9, 0), (9, 0)] ∧
    junctionStep 10 base10P11Ov 9 0 false
      (junctionRootState 10 base10P11Ov base10P11ABits 2) 9 0 =
      [junctionRootState 10 base10P11Ov base10P11ABits 2] :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem p12_root_props {aBits : List Bool}
    (haBits : aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool))) :
    let phs := (junctionRootState 10 base10P12Ov aBits 0).phases
    let u0 := 9 * (if aBits.getLastD false then 1 else 0)
    let v0 := 9 - u0
    phs.length = 12 ∧
    (phs.getD 0 ⟨0, 0, 0⟩).a ≠ (phs.getD 0 ⟨0, 0, 0⟩).c ∧
    9 * (phs.getD 11 ⟨0, 0, 0⟩).a = u0 ∧
    9 * (1 - (phs.getD 11 ⟨0, 0, 0⟩).a) = v0 ∧
    stepPhasesList 10 base10P12Ov phs u0 v0 = [((u0, v0), phs)] ∧
    (junctionRootState 10 base10P12Ov aBits 1).fifo = [(u0, v0)] := by
  rcases List.mem_cons.mp haBits with rfl | hm1
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rcases List.mem_cons.mp hm1 with rfl | hm2
    · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    · simp only [List.mem_singleton] at hm2; subst hm2
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem exists_canon_rotation_of_base10 {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ) (hp2 : 2 ≤ p) :
    ∃ rot < p,
      let ovRot := (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1)
      ovRot ∈ canonEndTrueNecklaces p ∧
      ovRot.count true = totalSlope T.canonSegs * Δ := by
  let ov0 := (List.range p).map (fun t => T.overflowBit t == 1)
  have hlen0 : ov0.length = p := by simp [ov0]
  have hglob := global_growth_identity hV hCl
  have htrue : true ∈ ov0 := by
    by_contra hno
    have hall0 : ∀ t ∈ Finset.range p, T.overflowBit t = 0 := by
      intro t ht
      have ht_lt : t < p := Finset.mem_range.mp ht
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hglob.1 t ht_lt) with h0 | h1
      · exact h0
      · exfalso; apply hno; simp only [ov0, List.mem_map, List.mem_range]
        exact ⟨t, ht_lt, by simp [h1]⟩
    have hsum0 : ∑ t ∈ Finset.range p, T.overflowBit t = 0 := Finset.sum_eq_zero hall0
    have hpos : 1 ≤ T.k * Δ := Nat.mul_le_mul hV.2.1 hCl.2.1
    have := hglob.2.2.1; omega
  have hcnt_eq : ov0.count true = ∑ t ∈ Finset.range p, T.overflowBit t := by
    have haux : ∀ n ≤ p,
        ((List.range n).map (fun t => T.overflowBit t == 1)).count true =
          ∑ t ∈ Finset.range n, T.overflowBit t := by
      intro n; induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hle
        rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ,
          ih (by omega)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hglob.1 n (by omega)) with h | h <;>
          simp [h]
    exact haux p (le_refl p)
  have h2le : 2 * ov0.count true ≤ p := by
    rw [hcnt_eq]; exact (base10_two_lambda_le_period hV hb10 hCl).1
  rcases exists_canonEndTrue_rotation hp2 hlen0 htrue h2le with ⟨rot, hrot_lt, hmem_neck⟩
  have hrot_eq : rotateList ov0 rot =
      (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1) := by
    apply List.ext_getElem (by rw [rotateList_length, hlen0]; simp)
    intro i hi1 _
    rw [getElem_rotateList ov0 (by omega) rot i hi1]
    simp [ov0, hlen0]
  refine ⟨rot, hrot_lt, hrot_eq ▸ hmem_neck, ?_⟩
  rw [← hrot_eq, rotateList_count_true, hcnt_eq, hglob.2.1, hV.totalSlope_canonSegs]

private theorem lenInt_bounds_of_B {sL sR : Seg} {A m : ℕ}
    (hsL_pos : 0 < sL.slope) (hsR_pos : 0 < sR.slope)
    (hm : A + 2 * ((max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
                   (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat) + 20 ≤ m) :
    let B := (max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
             (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat
    0 ≤ sL.lenInt m ∧
    0 ≤ sR.lenInt m ∧
    A + B + 20 ≤ (sL.lenInt m).toNat ∧
    A + B + 20 ≤ (sR.lenInt m).toNat ∧
    ((sL.lenInt m).toNat : ℤ) ≤ (sL.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
    (sL.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ ((sL.lenInt m).toNat : ℤ) ∧
    ((sR.lenInt m).toNat : ℤ) ≤ (sR.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
    (sR.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ ((sR.lenInt m).toNat : ℤ) := by
  intro B
  have hcL1 : -sL.const ≤ ((max 0 (-sL.const)).toNat : ℤ) := by omega
  have hcL2 : sL.const ≤ ((max 0 sL.const).toNat : ℤ) := by omega
  have hcR1 : -sR.const ≤ ((max 0 (-sR.const)).toNat : ℤ) := by omega
  have hcR2 : sR.const ≤ ((max 0 sR.const).toNat : ℤ) := by omega
  have hL_abs : -(B : ℤ) ≤ sL.const ∧ sL.const ≤ (B : ℤ) := by dsimp only [B]; omega
  have hR_abs : -(B : ℤ) ≤ sR.const ∧ sR.const ≤ (B : ℤ) := by dsimp only [B]; omega
  have hm' : A + 2 * B + 20 ≤ m := hm
  have hmul1 : (1 : ℤ) * (m : ℤ) ≤ (sL.slope : ℤ) * (m : ℤ) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hmul2 : (1 : ℤ) * (m : ℤ) ≤ (sR.slope : ℤ) * (m : ℤ) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  clear hm hcL1 hcL2 hcR1 hcR2
  dsimp only [Seg.lenInt]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem gap_of_bounds_left {kStar pLen qLen L1 L2 J B m : ℕ}
    (h1 : (L1 : ℤ) ≤ (m : ℤ) + (B : ℤ))
    (h2 : 2 * (m : ℤ) - (B : ℤ) ≤ (L2 : ℤ))
    (hm : kStar + pLen + qLen + J + 2 * B + 20 ≤ m) :
    pLen + L1 + J < qLen + L2 := by omega

private theorem gap_of_bounds_right {kStar pLen qLen L1 L2 J B m : ℕ}
    (h1 : (L2 : ℤ) ≤ (m : ℤ) + (B : ℤ))
    (h2 : 2 * (m : ℤ) - (B : ℤ) ≤ (L1 : ℤ))
    (hm : kStar + pLen + qLen + J + 2 * B + 20 ≤ m) :
    qLen + L2 + J < pLen + L1 := by omega

private theorem extract_junction_walk_dbuf1 {p J : ℕ} {ov aBits : List Bool}
    {Wseq : ℕ → List ℕ} {pre mid suf : List Seg} {sL sR : Seg} {m kStar : ℕ}
    (hp : 1 ≤ p)
    (hov_eq : (List.range p).map (fun t => stepOverflow 10 (Wseq t) == 1) = ov)
    (hWseq_val : ∀ t, ValidMSB 10 (Wseq t))
    (hWseq_step : ∀ t, Wseq (t + 1) = revAddWord 10 (Wseq t))
    (hcan : IsCanonicalWord 10 (pre ++ [sL] ++ mid ++ [sR] ++ suf))
    (hpre : ∀ s ∈ pre, s.slope = 0)
    (hsuf : ∀ s ∈ suf, s.slope = 0)
    (hsL_pos : 0 < sL.slope) (hsR_pos : 0 < sR.slope)
    (hmin1 : min sL.slope sR.slope = 1)
    (hW0 : Wseq 0 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) m)
    (hWp : Wseq p = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) (m + 1))
    (hpLen_le : (evalSegs pre 0).length ≤ kStar)
    (hqLen_le : (evalSegs suf.reverse 0).length ≤ kStar)
    (hm_th : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) + (J + 2) ≤ m)
    (hm_big : kStar + (evalSegs pre 0).length + (evalSegs suf.reverse 0).length + J +
      2 * ((max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat) + 20 ≤ m)
    (hphs_k : (trajOuterState 10 p Wseq kStar).phases =
      (junctionRootState 10 ov aBits 0).phases)
    (hu0_eq : sL.digit = 9 * (if aBits.getLastD false then 1 else 0))
    (hv0_eq : sR.digit = 9 - 9 * (if aBits.getLastD false then 1 else 0))
    (hloop : stepPhasesList 10 ov (junctionRootState 10 ov aBits 0).phases
      (9 * (if aBits.getLastD false then 1 else 0))
      (9 - 9 * (if aBits.getLastD false then 1 else 0)) =
      [((9 * (if aBits.getLastD false then 1 else 0),
         9 - 9 * (if aBits.getLastD false then 1 else 0)),
        (junctionRootState 10 ov aBits 0).phases)])
    (hfifo1 : (junctionRootState 10 ov aBits 1).fifo =
      [(9 * (if aBits.getLastD false then 1 else 0),
        9 - 9 * (if aBits.getLastD false then 1 else 0))]) :
    ∃ cols stEnd, cols.length = J ∧
      ValidJunctionWalk 10 ov
        (9 * (if aBits.getLastD false then 1 else 0))
        (9 - 9 * (if aBits.getLastD false then 1 else 0))
        true (junctionRootState 10 ov aBits 1) cols stEnd := by
  let W := pre ++ [sL] ++ mid ++ [sR] ++ suf
  let u0 := 9 * (if aBits.getLastD false then 1 else 0)
  let v0 := 9 - u0
  let phsRoot := (junctionRootState 10 ov aBits 0).phases
  let B := (max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat
  have hcan' : IsCanonicalWord 10 W := hcan
  have hm_th' : wordThresh W + (J + 2) ≤ m := hm_th
  have hW0' : Wseq 0 = evalSegs W m := hW0
  have hWp' : Wseq p = evalSegs W (m + 1) := hWp
  have hu0' : sL.digit = u0 := hu0_eq
  have hv0' : sR.digit = v0 := hv0_eq
  have hloop' : stepPhasesList 10 ov phsRoot u0 v0 = [((u0, v0), phsRoot)] := hloop
  have hfifo1' : (junctionRootState 10 ov aBits 1).fifo = [(u0, v0)] := hfifo1
  have hsufRev : ∀ s ∈ suf.reverse, s.slope = 0 := fun s hs => hsuf s (List.mem_reverse.mp hs)
  have hpre_m : evalSegs pre m = evalSegs pre 0 := evalSegs_slope_zero hpre m 0
  have hpre_m1 : evalSegs pre (m + 1) = evalSegs pre 0 := evalSegs_slope_zero hpre (m + 1) 0
  have hsufR_m : evalSegs suf.reverse m = evalSegs suf.reverse 0 := evalSegs_slope_zero hsufRev m 0
  have hsufR_m1 : evalSegs suf.reverse (m + 1) = evalSegs suf.reverse 0 :=
    evalSegs_slope_zero hsufRev (m + 1) 0
  let pLen := (evalSegs pre m).length
  let qLen := (evalSegs suf.reverse m).length
  have hpLen_eq : pLen = (evalSegs pre 0).length := congrArg List.length hpre_m
  have hqLen_eq : qLen = (evalSegs suf.reverse 0).length := congrArg List.length hsufR_m
  let L1 := (sL.lenInt m).toNat
  let L2 := (sR.lenInt m).toNat
  have hm_big' : kStar + pLen + qLen + J + 2 * B + 20 ≤ m := by
    rw [hpLen_eq, hqLen_eq]; exact hm_big
  have ⟨hsL_nn, hsR_nn, hL1_ge, hL2_ge, hL1_ub0, hL1_lb0, hL2_ub0, hL2_lb0⟩ :
      0 ≤ sL.lenInt m ∧
      0 ≤ sR.lenInt m ∧
      kStar + pLen + qLen + J + B + 20 ≤ L1 ∧
      kStar + pLen + qLen + J + B + 20 ≤ L2 ∧
      (L1 : ℤ) ≤ (sL.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
      (sL.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ (L1 : ℤ) ∧
      (L2 : ℤ) ≤ (sR.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
      (sR.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ (L2 : ℤ) :=
    lenInt_bounds_of_B hsL_pos hsR_pos hm_big'
  have hL1_m1 : (sL.lenInt (m + 1)).toNat = L1 + sL.slope := by
    simpa [L1] using seg_lenInt_add_toNat sL (Δ := 1) hsL_nn
  have hL2_m1 : (sR.lenInt (m + 1)).toNat = L2 + sR.slope := by
    simpa [L2] using seg_lenInt_add_toNat sR (Δ := 1) hsR_nn
  let tailL := mid ++ [sR] ++ suf
  let tailR := mid.reverse ++ [sL] ++ pre.reverse
  have hW_L : W = pre ++ [sL] ++ tailL := by simp [W, tailL, List.append_assoc]
  have hW_R : W.reverse = suf.reverse ++ [sR] ++ tailR := by
    simp [W, tailR, List.reverse_append, List.append_assoc]
  have hW0_rev : (Wseq 0).reverse = evalSegs W.reverse m := by rw [hW0', evalSegs_reverse]
  have hWp_rev : (Wseq p).reverse = evalSegs W.reverse (m + 1) := by rw [hWp', evalSegs_reverse]
  have hcan_rev : IsCanonicalWord 10 W.reverse :=
    ⟨fun s hs => hcan.1 s (List.mem_reverse.mp hs), adjDistinct_reverse hcan.2⟩
  have hW0_len : (Wseq 0).length = pLen + L1 + (evalSegs mid m).length + L2 + qLen := by
    rw [hW0']
    have hq_rev : (evalSegs suf m).length = qLen := by
      dsimp only [qLen]; rw [← evalSegs_reverse, List.length_reverse]
    simp only [W, evalSegs_append, evalSegs, List.length_append, Seg.eval,
      List.length_replicate, List.length_nil, Nat.add_zero, hq_rev]
    rfl
  let nStart := min (pLen + L1) (qLen + L2)
  have hkStar_le : kStar ≤ nStart := by dsimp only [nStart]; omega
  have hnStart_len : nStart + J + 2 ≤ (Wseq 0).length := by dsimp only [nStart]; omega
  have hWseq_len_mono : ∀ t, (Wseq 0).length ≤ (Wseq t).length := by
    intro t
    induction t with
    | zero => exact le_refl _
    | succ t ih =>
      rw [hWseq_step t, revAddWord_length (by decide) (hWseq_val t).2.1]
      omega
  let σ := fun d => trajOuterState 10 p Wseq d
  have hphs_k' : (σ kStar).phases = phsRoot := hphs_k
  have htraj_step : ∀ d < nStart + J,
      (((Wseq p).getD d 0, (Wseq p).reverse.getD d 0), (σ (d + 1)).phases) ∈
        stepPhasesList 10 ov (σ d).phases ((Wseq 0).getD d 0) ((Wseq 0).reverse.getD d 0) := by
    intro d hd
    have hne_rng : List.range p ≠ [] := by simp; omega
    have htraj := stepPhasesList_traj 10 (W := Wseq) (List.range p) d
      (fun t _ => by
        refine ⟨hWseq_val t, ?_, hWseq_step t⟩
        have := hWseq_len_mono t; omega)
      (by decide) 0 hne_rng
      (by cases p with | zero => omega | succ p' => simp [List.range_succ_eq_map])
      (fun _ _ => by simp)
    have hlast_rng : (List.range p).getLast hne_rng = p - 1 := by
      rw [List.getLast_eq_getElem]; simp
    have hp1 : p - 1 + 1 = p := by omega
    simp only [hlast_rng, hp1, hov_eq] at htraj
    exact htraj
  have hphs_prop : ∀ j ≤ nStart - kStar, (σ (kStar + j)).phases = phsRoot := by
    intro j
    induction j with
    | zero => intro _; simpa using hphs_k'
    | succ j ih =>
      intro hj
      have hd := ih (by omega)
      have hst := htraj_step (kStar + j) (by omega)
      have hhi : (Wseq 0).getD (kStar + j) 0 = u0 := by
        rw [hW0', hW_L, evalSegs_prefix_run_digit (by dsimp only [pLen] at *; omega)
          (by dsimp only [pLen, L1, nStart] at *; omega), hu0']
      have hlo : (Wseq 0).reverse.getD (kStar + j) 0 = v0 := by
        rw [hW0_rev, hW_R, evalSegs_prefix_run_digit (by dsimp only [qLen] at *; omega)
          (by dsimp only [qLen, L2, nStart] at *; omega), hv0']
      rw [hd, hhi, hlo, hloop', List.mem_singleton] at hst
      have hadd : kStar + (j + 1) = kStar + j + 1 := by omega
      rw [hadd]
      exact (Prod.mk.inj hst).2
  have hphs_nStart : (σ nStart).phases = phsRoot := by
    have h := hphs_prop (nStart - kStar) (le_refl _)
    have hadd : kStar + (nStart - kStar) = nStart := by omega
    rwa [hadd] at h
  have hWp_nStart : (Wseq p).getD nStart 0 = u0 ∧ (Wseq p).reverse.getD nStart 0 = v0 := by
    refine ⟨?_, ?_⟩
    · rw [hWp', hW_L,
        evalSegs_prefix_run_digit (by rw [hpre_m1]; omega)
          (by rw [hpre_m1, hL1_m1]; dsimp only [nStart] at *; omega),
        hu0']
    · rw [hWp_rev, hW_R,
        evalSegs_prefix_run_digit (by rw [hsufR_m1]; omega)
          (by rw [hsufR_m1, hL2_m1]; dsimp only [nStart] at *; omega),
        hv0']
  have hcol_nStart_ne : ¬ ((Wseq 0).getD nStart 0 = u0 ∧ (Wseq 0).reverse.getD nStart 0 = v0) := by
    intro ⟨h1, h2⟩
    by_cases hle : pLen + L1 ≤ qLen + L2
    · have hn : nStart = pLen + L1 := min_eq_left hle
      have hne := (evalSegs_after_first_grow_ne (m := m) (hW_L ▸ hcan')
        (by intro h; have hl := congrArg List.length h
            simp only [tailL, List.length_append, List.length_singleton, List.length_nil] at hl
            omega)
        (by rw [← hW_L]; omega)).2
      rw [← hW_L, ← hW0'] at hne
      rw [hn] at h1
      dsimp only [pLen, L1] at h1
      rw [← hu0'] at h1
      exact hne h1
    · have hn : nStart = qLen + L2 := min_eq_right (by omega)
      have hne := (evalSegs_after_first_grow_ne (m := m) (hW_R ▸ hcan_rev)
        (by intro h; have hl := congrArg List.length h
            simp only [tailR, List.length_append, List.length_singleton, List.length_nil] at hl
            omega)
        (by rw [← hW_R, wordThresh_reverse]; omega)).2
      rw [← hW_R, ← hW0_rev] at hne
      rw [hn] at h2
      dsimp only [qLen, L2] at h2
      rw [← hv0'] at h2
      exact hne h2
  have hshift : ∀ d, nStart ≤ d → d < nStart + J →
      (Wseq p).getD (d + 1) 0 = (Wseq 0).getD d 0 ∧
      (Wseq p).reverse.getD (d + 1) 0 = (Wseq 0).reverse.getD d 0 := by
    intro d hd_lo hd_hi
    have htailL_pos : 0 < totalSlope tailL := by
      simp only [tailL, totalSlope_append, totalSlope]; omega
    have htailR_pos : 0 < totalSlope tailR := by
      simp only [tailR, totalSlope_append, totalSlope]; omega
    by_cases hsL1 : sL.slope = 1
    · refine ⟨?_, ?_⟩
      · rw [hWp', hW0', hW_L]
        exact outer_run_shift_match (m := m) (J := J) (hW_L ▸ hcan'.1) hpre hsL1 htailL_pos
          (by rw [← hW_L]; omega)
          (by dsimp only [pLen] at *; omega)
          (by dsimp only [pLen, L1, nStart] at *; omega)
      · by_cases hsR1 : sR.slope = 1
        · rw [hWp_rev, hW0_rev, hW_R]
          exact outer_run_shift_match (m := m) (J := J) (hW_R ▸ hcan_rev.1) hsufRev hsR1 htailR_pos
            (by rw [← hW_R, wordThresh_reverse]; omega)
            (by dsimp only [qLen] at *; omega)
            (by dsimp only [qLen, L2, nStart] at *; omega)
        · have hL1_ub : (L1 : ℤ) ≤ (m : ℤ) + (B : ℤ) := by
            simpa only [hsL1, Nat.cast_one, one_mul] using hL1_ub0
          have hL2_lb : 2 * (m : ℤ) - (B : ℤ) ≤ (L2 : ℤ) := by
            have hmul2_2 : (2 : ℤ) * (m : ℤ) ≤ (sR.slope : ℤ) * (m : ℤ) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            exact Int.le_trans (Int.sub_le_sub_right hmul2_2 _) hL2_lb0
          have hgap : pLen + L1 + J < qLen + L2 := gap_of_bounds_left hL1_ub hL2_lb hm_big'
          rw [hWp_rev, hW0_rev, hW_R,
            evalSegs_prefix_run_digit (by rw [hsufR_m1]; omega)
              (by rw [hsufR_m1, hL2_m1]; dsimp only [nStart] at *; omega),
            evalSegs_prefix_run_digit (by dsimp only [qLen] at *; omega)
              (by dsimp only [qLen, L2, nStart] at *; omega)]
    · have hsR1 : sR.slope = 1 := by omega
      have hL2_ub : (L2 : ℤ) ≤ (m : ℤ) + (B : ℤ) := by
        simpa only [hsR1, Nat.cast_one, one_mul] using hL2_ub0
      have hL1_lb : 2 * (m : ℤ) - (B : ℤ) ≤ (L1 : ℤ) := by
        have hmul1_2 : (2 : ℤ) * (m : ℤ) ≤ (sL.slope : ℤ) * (m : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        exact Int.le_trans (Int.sub_le_sub_right hmul1_2 _) hL1_lb0
      have hgap : qLen + L2 + J < pLen + L1 := gap_of_bounds_right hL2_ub hL1_lb hm_big'
      refine ⟨?_, ?_⟩
      · rw [hWp', hW0', hW_L,
          evalSegs_prefix_run_digit (by rw [hpre_m1]; omega)
            (by rw [hpre_m1, hL1_m1]; dsimp only [nStart] at *; omega),
          evalSegs_prefix_run_digit (by dsimp only [pLen] at *; omega)
            (by dsimp only [pLen, L1, nStart] at *; omega)]
      · rw [hWp_rev, hW0_rev, hW_R]
        exact outer_run_shift_match (m := m) (J := J) (hW_R ▸ hcan_rev.1) hsufRev hsR1 htailR_pos
          (by rw [← hW_R, wordThresh_reverse]; omega)
          (by dsimp only [qLen] at *; omega)
          (by dsimp only [qLen, L2, nStart] at *; omega)
  let τ : ℕ → TransducerState := fun d =>
    ⟨(σ d).phases, [((Wseq p).getD d 0, (Wseq p).reverse.getD d 0)]⟩
  have hτ_root : τ nStart = junctionRootState 10 ov aBits 1 := by
    change TransducerState.mk (σ nStart).phases
        [((Wseq p).getD nStart 0, (Wseq p).reverse.getD nStart 0)] =
      TransducerState.mk (junctionRootState 10 ov aBits 1).phases
        (junctionRootState 10 ov aBits 1).fifo
    rw [hphs_nStart, hWp_nStart.1, hWp_nStart.2, hfifo1']
    rfl
  have hstep_τ : ∀ d, nStart ≤ d → d < nStart + J →
      τ (d + 1) ∈ junctionStep 10 ov u0 v0 (d == nStart) (τ d)
        ((Wseq 0).getD d 0) ((Wseq 0).reverse.getD d 0) := by
    intro d hd_lo hd_hi
    have hd_len0 : d < (Wseq 0).length := by omega
    have hhi_lt : (Wseq 0).getD d 0 < 10 := by
      rw [getD_eq_getElem_of_lt _ _ hd_len0]
      exact (hWseq_val 0).2.1 _ (List.getElem_mem _)
    have hlo_lt : (Wseq 0).reverse.getD d 0 < 10 := by
      rw [getD_eq_getElem_of_lt _ _ (by simp [hd_len0])]
      exact (hWseq_val 0).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
    have hnot_root :
        (!((d == nStart) && ((Wseq 0).getD d 0 == u0) && ((Wseq 0).reverse.getD d 0 == v0))) = true := by
      by_cases heq : d = nStart
      · rw [heq]
        simp only [beq_self_eq_true, Bool.true_and]
        cases h1 : ((Wseq 0).getD nStart 0 == u0) <;> cases h2 : ((Wseq 0).reverse.getD nStart 0 == v0)
        · rfl
        · rfl
        · rfl
        · exfalso; exact hcol_nStart_ne ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
      · rw [beq_false_of_ne heq]; rfl
    have hcond : (decide ((Wseq 0).getD d 0 < 10) && decide ((Wseq 0).reverse.getD d 0 < 10) &&
        !((d == nStart) && ((Wseq 0).getD d 0 == u0) && ((Wseq 0).reverse.getD d 0 == v0))) = true := by
      rw [decide_eq_true hhi_lt, decide_eq_true hlo_lt, hnot_root]; rfl
    have hsh := hshift d hd_lo hd_hi
    unfold junctionStep
    simp only [hcond, ↓reduceIte, τ, List.mem_filterMap]
    refine ⟨(_, (σ (d + 1)).phases), htraj_step d hd_hi, ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.nil_append, Option.some.injEq]
    rw [hsh.1, hsh.2]
  have hwalk_build : ∀ n ≤ J,
      ∃ cols : List (ℕ × ℕ), cols.length = n ∧
        ValidJunctionWalk 10 ov u0 v0 true (τ nStart) cols (τ (nStart + n)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], rfl, .nil true (τ nStart)⟩
    | succ n ih =>
      intro hle
      rcases ih (by omega) with ⟨cols, hlen_c, hw_n⟩
      have hs_n := hstep_τ (nStart + n) (by omega) (by omega)
      have hflag : (if cols.isEmpty then true else false) = ((nStart + n) == nStart) := by
        cases cols with
        | nil =>
          have hn0 : n = 0 := by simpa using hlen_c.symm
          simp [hn0]
        | cons _ _ =>
          have hn0 : n ≠ 0 := by simp at hlen_c; omega
          have hne : nStart + n ≠ nStart := by omega
          simp [beq_false_of_ne hne]
      rw [← hflag] at hs_n
      refine ⟨cols ++ [((Wseq 0).getD (nStart + n) 0, (Wseq 0).reverse.getD (nStart + n) 0)],
        by simp [hlen_c], ?_⟩
      have hadd : nStart + (n + 1) = nStart + n + 1 := by omega
      rw [hadd]
      exact hw_n.append (.cons hs_n (.nil false _))
  rcases hwalk_build J (le_refl J) with ⟨cols, hcols_len, hwalk⟩
  rw [hτ_root] at hwalk
  exact ⟨cols, τ (nStart + J), hcols_len, hwalk⟩

private theorem extract_center_hit_dbuf2 {Δ : ℕ}
    {Wseq : ℕ → List ℕ} {pre mid suf : List Seg} {sL sR : Seg} {m kStar : ℕ}
    (hov_eq : (List.range 11).map (fun t => stepOverflow 10 (Wseq t) == 1) = base10P11Ov)
    (hWseq_val : ∀ t, ValidMSB 10 (Wseq t))
    (hWseq_step : ∀ t, Wseq (t + 1) = revAddWord 10 (Wseq t))
    (hcan : IsCanonicalWord 10 (pre ++ [sL] ++ mid ++ [sR] ++ suf))
    (hpre : ∀ s ∈ pre, s.slope = 0)
    (hmid : ∀ s ∈ mid, s.slope = 0)
    (hsuf : ∀ s ∈ suf, s.slope = 0)
    (hsL_pos : 0 < sL.slope) (hsR_pos : 0 < sR.slope)
    (hsL_Δ : sL.slope * Δ = 2) (hsR_Δ : sR.slope * Δ = 2)
    (hW0 : Wseq 0 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) m)
    (hW11 : Wseq 11 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) (m + Δ))
    (hpLen_le : (evalSegs pre 0).length ≤ kStar)
    (hqLen_le : (evalSegs suf.reverse 0).length ≤ kStar)
    (hm_th : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) ≤ m)
    (hm_big : kStar + (evalSegs pre 0).length + (evalSegs mid 0).length +
      (evalSegs suf.reverse 0).length +
      2 * ((max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat) + 20 ≤ m)
    (hphs_k : (trajOuterState 10 11 Wseq kStar).phases =
      (junctionRootState 10 base10P11Ov base10P11ABits 0).phases)
    (hu0_eq : sL.digit = 9) (hv0_eq : sR.digit = 0) :
    ∃ cols stEnd,
      ValidJunctionWalk 10 base10P11Ov 9 0 true
        (junctionRootState 10 base10P11Ov base10P11ABits 2) cols stEnd ∧
      isCenterHit 10 base10P11Ov stEnd = true := by
  let W := pre ++ [sL] ++ mid ++ [sR] ++ suf
  let B := (max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat
  have hW0' : Wseq 0 = evalSegs W m := hW0
  have hW11' : Wseq 11 = evalSegs W (m + Δ) := hW11
  have hsufRev : ∀ s ∈ suf.reverse, s.slope = 0 := fun s hs => hsuf s (List.mem_reverse.mp hs)
  have hmidRev : ∀ s ∈ mid.reverse, s.slope = 0 := fun s hs => hmid s (List.mem_reverse.mp hs)
  have hpreRev : ∀ s ∈ pre.reverse, s.slope = 0 := fun s hs => hpre s (List.mem_reverse.mp hs)
  have hpre_m : evalSegs pre m = evalSegs pre 0 := evalSegs_slope_zero hpre m 0
  have hpre_md : evalSegs pre (m + Δ) = evalSegs pre 0 := evalSegs_slope_zero hpre (m + Δ) 0
  have hmid_m : evalSegs mid m = evalSegs mid 0 := evalSegs_slope_zero hmid m 0
  have hsufR_m : evalSegs suf.reverse m = evalSegs suf.reverse 0 := evalSegs_slope_zero hsufRev m 0
  have hsufR_md : evalSegs suf.reverse (m + Δ) = evalSegs suf.reverse 0 :=
    evalSegs_slope_zero hsufRev (m + Δ) 0
  let pLen := (evalSegs pre m).length
  let mLen := (evalSegs mid m).length
  let qLen := (evalSegs suf.reverse m).length
  have hpLen_eq : pLen = (evalSegs pre 0).length := congrArg List.length hpre_m
  have hmLen_eq : mLen = (evalSegs mid 0).length := congrArg List.length hmid_m
  have hqLen_eq : qLen = (evalSegs suf.reverse 0).length := congrArg List.length hsufR_m
  have hmLen_rev : (evalSegs mid.reverse m).length = mLen := by
    dsimp only [mLen]; rw [← evalSegs_reverse, List.length_reverse]
  let L1 := (sL.lenInt m).toNat
  let L2 := (sR.lenInt m).toNat
  have hm_big' : kStar + pLen + mLen + qLen + 2 * B + 20 ≤ m := by
    rw [hpLen_eq, hmLen_eq, hqLen_eq]; exact hm_big
  have ⟨hsL_nn, hsR_nn, hL1_ge, hL2_ge, _, _, _, _⟩ :
      0 ≤ sL.lenInt m ∧
      0 ≤ sR.lenInt m ∧
      kStar + pLen + mLen + qLen + B + 20 ≤ L1 ∧
      kStar + pLen + mLen + qLen + B + 20 ≤ L2 ∧
      (L1 : ℤ) ≤ (sL.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
      (sL.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ (L1 : ℤ) ∧
      (L2 : ℤ) ≤ (sR.slope : ℤ) * (m : ℤ) + (B : ℤ) ∧
      (sR.slope : ℤ) * (m : ℤ) - (B : ℤ) ≤ (L2 : ℤ) :=
    lenInt_bounds_of_B hsL_pos hsR_pos hm_big'
  have hL1_md : (sL.lenInt (m + Δ)).toNat = L1 + 2 := by
    rw [seg_lenInt_add_toNat sL hsL_nn, hsL_Δ]
  have hL2_md : (sR.lenInt (m + Δ)).toNat = L2 + 2 := by
    rw [seg_lenInt_add_toNat sR hsR_nn, hsR_Δ]
  have hW_rev : W.reverse = suf.reverse ++ [sR] ++ mid.reverse ++ [sL] ++ pre.reverse := by
    simp [W, List.reverse_append, List.append_assoc]
  have hW0_rev : (Wseq 0).reverse = evalSegs W.reverse m := by rw [hW0', evalSegs_reverse]
  have hW11_rev : (Wseq 11).reverse = evalSegs W.reverse (m + Δ) := by rw [hW11', evalSegs_reverse]
  have hcan_rev : IsCanonicalWord 10 W.reverse :=
    ⟨fun s hs => hcan.1 s (List.mem_reverse.mp hs), adjDistinct_reverse hcan.2⟩
  have hmatch_hi := sym_two_run_shift_match (m := m) hcan.1 hpre hmid hsuf hsL_Δ hsR_Δ hm_th
  have hmatch_lo := sym_two_run_shift_match (m := m) (hW_rev ▸ hcan_rev.1) hsufRev hmidRev hpreRev
    hsR_Δ hsL_Δ (by rw [← hW_rev, wordThresh_reverse]; exact hm_th)
  have hlen11_eq : (Wseq 11).length = (Wseq 0).length + 4 := by
    rw [hW11', hW0']; exact hmatch_hi.1
  have hshift_hi : ∀ d, pLen ≤ d → d < pLen + L1 + mLen + L2 →
      (Wseq 11).getD (d + 2) 0 = (Wseq 0).getD d 0 := by
    intro d hlo hhi; rw [hW11', hW0']; exact hmatch_hi.2 d hlo hhi
  have hshift_lo : ∀ d, qLen ≤ d → d < qLen + L2 + mLen + L1 →
      (Wseq 11).reverse.getD (d + 2) 0 = (Wseq 0).reverse.getD d 0 := by
    intro d hlo hhi
    rw [hW11_rev, hW0_rev, hW_rev]
    exact hmatch_lo.2 d hlo (by rw [hmLen_rev]; exact hhi)
  have hW0_len : (Wseq 0).length = pLen + L1 + mLen + L2 + qLen := by
    rw [hW0']
    have hq_rev : (evalSegs suf m).length = qLen := by
      dsimp only [qLen]; rw [← evalSegs_reverse, List.length_reverse]
    simp only [W, evalSegs_append, evalSegs, List.length_append, Seg.eval,
      List.length_replicate, List.length_nil, Nat.add_zero, hq_rev]
    rfl
  let N := (Wseq 0).length
  let midIdx := N / 2
  have hkStar_lt_mid : kStar < midIdx := by dsimp only [midIdx, N]; omega
  have hmid_lt_hi : midIdx < pLen + L1 + mLen + L2 := by dsimp only [midIdx, N]; omega
  have hmid_lt_lo : midIdx < qLen + L2 + mLen + L1 := by dsimp only [midIdx, N]; omega
  have hWseq_len_mono : ∀ t, N ≤ (Wseq t).length := by
    intro t
    induction t with
    | zero => exact le_refl _
    | succ t ih =>
      rw [hWseq_step t, revAddWord_length (by decide) (hWseq_val t).2.1]
      omega
  let σ := fun d => trajOuterState 10 11 Wseq d
  have htraj_step : ∀ d < midIdx,
      (((Wseq 11).getD d 0, (Wseq 11).reverse.getD d 0), (σ (d + 1)).phases) ∈
        stepPhasesList 10 base10P11Ov (σ d).phases ((Wseq 0).getD d 0) ((Wseq 0).reverse.getD d 0) := by
    intro d hd
    have hne_rng : List.range 11 ≠ [] := by decide
    have htraj := stepPhasesList_traj 10 (W := Wseq) (List.range 11) d
      (fun t _ => by
        refine ⟨hWseq_val t, ?_, hWseq_step t⟩
        have := hWseq_len_mono t; dsimp only [midIdx, N] at hd ⊢; omega)
      (by decide) 0 hne_rng (by decide) (fun _ _ => by simp)
    have hlast_rng : (List.range 11).getLast hne_rng = 10 := by
      rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
    simp only [hlast_rng, hov_eq] at htraj
    exact htraj
  let τ : ℕ → TransducerState := fun d =>
    ⟨(σ d).phases,
     [((Wseq 11).getD d 0, (Wseq 11).reverse.getD d 0),
      ((Wseq 11).getD (d + 1) 0, (Wseq 11).reverse.getD (d + 1) 0)]⟩
  have hτ_root : τ kStar = junctionRootState 10 base10P11Ov base10P11ABits 2 := by
    have hW_L : W = pre ++ [sL] ++ (mid ++ [sR] ++ suf) := by simp [W, List.append_assoc]
    have hW_R : W.reverse = suf.reverse ++ [sR] ++ (mid.reverse ++ [sL] ++ pre.reverse) := by
      simp [hW_rev, List.append_assoc]
    have hk0_hi : (Wseq 11).getD kStar 0 = 9 := by
      rw [hW11', hW_L,
        evalSegs_prefix_run_digit (by rw [hpre_md]; omega)
          (by rw [hpre_md, hL1_md]; omega), hu0_eq]
    have hk1_hi : (Wseq 11).getD (kStar + 1) 0 = 9 := by
      rw [hW11', hW_L,
        evalSegs_prefix_run_digit (by rw [hpre_md]; omega)
          (by rw [hpre_md, hL1_md]; omega), hu0_eq]
    have hk0_lo : (Wseq 11).reverse.getD kStar 0 = 0 := by
      rw [hW11_rev, hW_R,
        evalSegs_prefix_run_digit (by rw [hsufR_md]; omega)
          (by rw [hsufR_md, hL2_md]; omega), hv0_eq]
    have hk1_lo : (Wseq 11).reverse.getD (kStar + 1) 0 = 0 := by
      rw [hW11_rev, hW_R,
        evalSegs_prefix_run_digit (by rw [hsufR_md]; omega)
          (by rw [hsufR_md, hL2_md]; omega), hv0_eq]
    change TransducerState.mk (σ kStar).phases
        [((Wseq 11).getD kStar 0, (Wseq 11).reverse.getD kStar 0),
         ((Wseq 11).getD (kStar + 1) 0, (Wseq 11).reverse.getD (kStar + 1) 0)] =
      TransducerState.mk (junctionRootState 10 base10P11Ov base10P11ABits 2).phases
        (junctionRootState 10 base10P11Ov base10P11ABits 2).fifo
    rw [hphs_k, hk0_hi, hk1_hi, hk0_lo, hk1_lo, p11_root_props.2.2.2.2.2.1]
    rfl
  have hstep_τ : ∀ d, kStar ≤ d → d < midIdx →
      τ (d + 1) ∈ junctionStep 10 base10P11Ov 9 0 false (τ d)
        ((Wseq 0).getD d 0) ((Wseq 0).reverse.getD d 0) := by
    intro d hd_lo hd_hi
    have hd_len0 : d < (Wseq 0).length := by dsimp only [midIdx, N] at hd_hi ⊢; omega
    have hhi_lt : (Wseq 0).getD d 0 < 10 := by
      rw [getD_eq_getElem_of_lt _ _ hd_len0]
      exact (hWseq_val 0).2.1 _ (List.getElem_mem _)
    have hlo_lt : (Wseq 0).reverse.getD d 0 < 10 := by
      rw [getD_eq_getElem_of_lt _ _ (by simp [hd_len0])]
      exact (hWseq_val 0).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
    have hcond : (decide ((Wseq 0).getD d 0 < 10) && decide ((Wseq 0).reverse.getD d 0 < 10) &&
        !(false && ((Wseq 0).getD d 0 == 9) && ((Wseq 0).reverse.getD d 0 == 0))) = true := by
      rw [decide_eq_true hhi_lt, decide_eq_true hlo_lt]; rfl
    have hsh1 := hshift_hi d (by omega) (by omega)
    have hsh2 := hshift_lo d (by omega) (by omega)
    unfold junctionStep
    simp only [hcond, ↓reduceIte, τ, List.mem_filterMap]
    refine ⟨(_, (σ (d + 1)).phases), htraj_step d hd_hi, ?_⟩
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.singleton_append, Option.some.injEq]
    have hd2 : d + 1 + 1 = d + 2 := rfl
    rw [hd2, hsh1, hsh2]
  have hwalk_build : ∀ n ≤ midIdx - kStar,
      ∃ cols : List (ℕ × ℕ),
        ValidJunctionWalk 10 base10P11Ov 9 0 false (τ kStar) cols (τ (kStar + n)) := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨[], .nil false (τ kStar)⟩
    | succ n ih =>
      intro hle
      rcases ih (by omega) with ⟨cols, hw_n⟩
      have hs_n := hstep_τ (kStar + n) (by omega) (by omega)
      have hflag : (if cols.isEmpty then false else false) = false := by cases cols <;> rfl
      refine ⟨cols ++ [((Wseq 0).getD (kStar + n) 0, (Wseq 0).reverse.getD (kStar + n) 0)], ?_⟩
      have hadd : kStar + (n + 1) = kStar + n + 1 := by omega
      rw [hadd]
      exact hw_n.append (by rw [hflag]; exact .cons hs_n (.nil false _))
  rcases hwalk_build (midIdx - kStar) (le_refl _) with ⟨colsRaw, hwalk_raw⟩
  have hadd_mid : kStar + (midIdx - kStar) = midIdx := by omega
  rw [hadd_mid, hτ_root] at hwalk_raw
  rcases strip_root_self_loops p11_root_props.2.2.2.2.2.2 hwalk_raw with ⟨cols, hwalk_true⟩
  have hcenter : stepCenterPhases 10 base10P11Ov (τ midIdx).phases (midSlice (Wseq 0) midIdx) =
      some (midSlice (Wseq 11) midIdx) := by
    have hne_rng : List.range 11 ≠ [] := by decide
    have hc := stepCenterPhases_traj 10 (W := Wseq) (List.range 11) midIdx
      (fun t _ => by
        refine ⟨hWseq_val t, ?_, hWseq_step t⟩
        have := hWseq_len_mono t; dsimp only [midIdx, N] at *; omega)
      (by decide) 0 hne_rng (by decide) (fun _ _ => by simp)
    have hlast_rng : (List.range 11).getLast hne_rng = 10 := by
      rw [List.getLast_eq_getElem, List.getElem_range, List.length_range]
    simp only [hlast_rng, hov_eq] at hc
    exact hc
  refine ⟨cols, τ midIdx, hwalk_true, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one N with hev | hodd
  · have hmid0_nil : midSlice (Wseq 0) midIdx = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [midSlice, List.length_take, List.length_drop]
      dsimp only [midIdx, N] at hev ⊢; omega
    have hmid11_eq : midSlice (Wseq 11) midIdx =
        (τ midIdx).fifo.map Prod.fst ++ [] ++ ((τ midIdx).fifo.map Prod.snd).reverse := by
      have hlen11 : (Wseq 11).length = 2 * midIdx + 4 := by
        dsimp only [midIdx, N] at hev ⊢; omega
      apply List.ext_getElem
      · simp only [midSlice, List.length_take, List.length_drop, hlen11, τ, List.length_append,
          List.length_reverse, List.length_map, List.length_cons, List.length_nil]
        omega
      · intro i hi1 _
        have hi4 : i < 4 := by
          simp only [midSlice, List.length_take, List.length_drop, hlen11] at hi1; omega
        simp only [midSlice, List.getElem_take, List.getElem_drop, τ, List.map_cons, List.map_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.append_nil]
        interval_cases i
        · simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by omega)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by omega)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_reverse]
          congr 1; omega
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_reverse]
          congr 1; omega
    unfold isCenterHit
    dsimp only
    simp only [Bool.or_eq_true]
    left
    rw [hmid0_nil, hmid11_eq] at hcenter
    rw [hcenter]
    exact beq_self_eq_true _
  · let z0 := (Wseq 0).getD midIdx 0
    have hz0_lt : z0 < 10 := by
      dsimp only [z0]
      rw [getD_eq_getElem_of_lt _ _ (by dsimp only [midIdx, N] at hodd ⊢; omega)]
      exact (hWseq_val 0).2.1 _ (List.getElem_mem _)
    have hmid0_sing : midSlice (Wseq 0) midIdx = [z0] := by
      apply List.ext_getElem
      · simp only [midSlice, List.length_take, List.length_drop, List.length_singleton]
        dsimp only [midIdx, N] at hodd ⊢; omega
      · intro i hi1 _
        have hi0 : i = 0 := by
          simp only [midSlice, List.length_take, List.length_drop] at hi1
          dsimp only [midIdx, N] at hodd hi1; omega
        subst hi0
        simp only [midSlice, List.getElem_take, List.getElem_drop, Nat.add_zero,
          List.getElem_cons_zero, z0]
        rw [getD_eq_getElem_of_lt _ _ (by dsimp only [midIdx, N] at hodd ⊢; omega)]
    have hmid11_eq : midSlice (Wseq 11) midIdx =
        (τ midIdx).fifo.map Prod.fst ++ [z0] ++ ((τ midIdx).fifo.map Prod.snd).reverse := by
      have hlen11 : (Wseq 11).length = 2 * midIdx + 5 := by
        dsimp only [midIdx, N] at hodd ⊢; omega
      apply List.ext_getElem
      · simp only [midSlice, List.length_take, List.length_drop, hlen11, τ, List.length_append,
          List.length_reverse, List.length_map, List.length_cons, List.length_nil]
        omega
      · intro i hi1 _
        have hi5 : i < 5 := by
          simp only [midSlice, List.length_take, List.length_drop, hlen11] at hi1; omega
        simp only [midSlice, List.getElem_take, List.getElem_drop, τ, List.map_cons, List.map_nil,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        interval_cases i
        · simp only [Nat.add_zero, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by omega)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by omega)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero, z0]
          rw [← hshift_hi midIdx (by omega) (by omega), getD_eq_getElem_of_lt _ _ (by omega)]
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_reverse]
          congr 1; omega
        · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_reverse]
          congr 1; omega
    unfold isCenterHit
    dsimp only
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    refine ⟨z0, List.mem_range.mpr hz0_lt, ?_⟩
    rw [hmid0_sing, hmid11_eq] at hcenter
    rw [hcenter]
    exact beq_self_eq_true _

private theorem base10_p11_nogo_of_certs (hCert : HighStateAutomatonCerts10Spec)
    {T : KRunTemplate} {Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes 11 Δ) : False := by
  have heven10 : Even T.b := by rw [hb10]; exact ⟨5, rfl⟩
  rcases exists_canon_rotation_of_base10 hV hb10 hCl (by decide) with ⟨rot, hrot_lt, hmem_neck, hcnt⟩
  rcases outer_rotation_soundness_strong hV hCl heven10 rot hrot_lt with
    ⟨M₀, kStar, hL_W, hL_Wr, hM₀⟩
  let ovRot := (List.range 11).map (fun t => T.overflowBit ((rot + t) % 11) == 1)
  let W := symWordIter T.b rot T.canonSegs
  have hcan : IsCanonicalWord 10 W := by
    have hc : IsCanonicalWord T.b W := (symWordIter_spec hV.1 rot hV.canonSegs_canonical).1
    rwa [hb10] at hc
  have hsl_W : totalSlope W = totalSlope T.canonSegs :=
    (symWordIter_spec hV.1 rot hV.canonSegs_canonical).2.1
  have hsl_pos : 0 < totalSlope W := hsl_W ▸ hV.totalSlope_pos
  have hM0_spec := hM₀ M₀ (le_refl M₀)
  rcases hM0_spec.2.2.2.2.1 with ⟨cols0, hne0, hwalk0, hhit0⟩
  rw [hb10] at hwalk0 hhit0
  have huniq0 := hCert.outer_p11_unique ovRot hmem_neck cols0 _ hne0 hwalk0 hhit0
  have hov_eq : ovRot = base10P11Ov := huniq0.1
  have hcnt4 : totalSlope W * Δ = 4 := by
    have h4 : base10P11Ov.count true = 4 := by decide
    rw [hsl_W, ← hcnt]
    change ovRot.count true = 4
    rw [hov_eq, h4]
  have huv_rot0 : T.outerFirstDigit rot = 9 ∧ T.outerLastDigit rot = 0 := by
    have hphs0 : (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases =
        (junctionRootState 10 base10P11Ov base10P11ABits 0).phases := by
      rw [hb10]; exact huniq0.2
    have hlen0 : (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length = 11 := by
      rw [hphs0]; exact p11_root_props.1
    have h0_lt : 0 < (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length := by
      omega
    have h10_lt : 10 < (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length := by
      omega
    have hget0 : (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[0]'h0_lt =
        (junctionRootState 10 base10P11Ov base10P11ABits 0).phases.getD 0 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h0_lt, hphs0]
    have hget10 : (trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[10]'h10_lt =
        (junctionRootState 10 base10P11Ov base10P11ABits 0).phases.getD 10 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h10_lt, hphs0]
    have huv : T.outerFirstDigit rot =
        (T.b - 1) * ((trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[10]'h10_lt).a ∧
        T.outerLastDigit rot =
        (T.b - 1) * (1 - ((trajOuterState T.b 11 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[10]'h10_lt).a) :=
      hM0_spec.2.2.2.2.2 h0_lt h10_lt (by rw [hget0]; exact p11_root_props.2.1)
    rw [hget10, hb10, p11_root_props.2.2.1] at huv
    simpa using huv
  have hne_fg : firstGrow W ≠ lastGrow W := by
    intro heq
    have h1 : T.outerFirstDigit rot = T.outerLastDigit rot := by
      unfold KRunTemplate.outerFirstDigit KRunTemplate.outerLastDigit
      exact congrArg (fun o => o.getD 0) heq
    omega
  rcases canonical_split_outer_runs hsl_pos hne_fg with
    ⟨pre, mid, suf, sL, sR, hW_eq, hpre, hsuf, hsL_pos, hsR_pos, hfg_W, hlg_W, hts_W⟩
  have hsL_dig : sL.digit = 9 := by
    have h : T.outerFirstDigit rot = sL.digit := by
      unfold KRunTemplate.outerFirstDigit; change (firstGrow W).getD 0 = sL.digit; rw [hfg_W]; rfl
    omega
  have hsR_dig : sR.digit = 0 := by
    have h : T.outerLastDigit rot = sR.digit := by
      unfold KRunTemplate.outerLastDigit; change (lastGrow W).getD 0 = sR.digit; rw [hlg_W]; rfl
    omega
  have hpLen_le : (evalSegs pre 0).length ≤ kStar := by
    have h1 : W = pre ++ sL :: (mid ++ [sR] ++ suf) := by rw [hW_eq]; simp [List.append_assoc]
    have hl := leadConstBound_prefix_zero (rest := mid ++ [sR] ++ suf) hpre hsL_pos
    rw [← h1] at hl
    have hL_W' : leadConstBound W ≤ kStar := hL_W
    rw [hl] at hL_W'
    exact hL_W'
  have hqLen_le : (evalSegs suf.reverse 0).length ≤ kStar := by
    have hsufR : ∀ s ∈ suf.reverse, s.slope = 0 := fun s hs => hsuf s (List.mem_reverse.mp hs)
    have h1 : W.reverse = suf.reverse ++ sR :: (mid.reverse ++ [sL] ++ pre.reverse) := by
      rw [hW_eq]; simp
    have hl := leadConstBound_prefix_zero (rest := mid.reverse ++ [sL] ++ pre.reverse) hsufR hsR_pos
    rw [← h1] at hl
    have hL_Wr' : leadConstBound W.reverse ≤ kStar := hL_Wr
    rw [hl] at hL_Wr'
    exact hL_Wr'
  have hcases : (min sL.slope sR.slope * Δ = 1) ∨
      (sL.slope * Δ = 2 ∧ sR.slope * Δ = 2 ∧ totalSlope mid = 0) := by
    rw [hts_W] at hcnt4
    have h2 : 2 * Δ ≤ (sL.slope + totalSlope mid + sR.slope) * Δ :=
      Nat.mul_le_mul_right Δ (by omega)
    have hΔ1 : 1 ≤ Δ := hCl.2.1
    have hΔ12 : Δ = 1 ∨ Δ = 2 := by omega
    rcases hΔ12 with rfl | rfl
    · by_cases hmin : min sL.slope sR.slope = 1
      · left; omega
      · right; omega
    · right; omega
  let B := (max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat
  rcases hcases with hmin1_Δ | ⟨hsL_Δ, hsR_Δ, hmid_sl0⟩
  · have hΔ1 : Δ = 1 := by
      have h1 : 1 ≤ min sL.slope sR.slope := by omega
      have hmul : 1 * Δ ≤ min sL.slope sR.slope * Δ := Nat.mul_le_mul_right Δ h1
      have := hCl.2.1
      omega
    have hmin1 : min sL.slope sR.slope = 1 := by rw [hΔ1] at hmin1_Δ; omega
    let m := max M₀ (max (wordThresh W + 7)
      (kStar + (evalSegs pre 0).length + (evalSegs suf.reverse 0).length + 5 + 2 * B + 20))
    have hm_M0 : M₀ ≤ m := le_max_left _ _
    have hm_th : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) + (5 + 2) ≤ m := by
      rw [← hW_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_big : kStar + (evalSegs pre 0).length + (evalSegs suf.reverse 0).length + 5 +
        2 * B + 20 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
    have hspec := hM₀ m hm_M0
    let Wseq := fun t => (revAddWord T.b)^[rot + t] (T.evalWord m)
    have hWseq_val : ∀ t, ValidMSB 10 (Wseq t) := fun t => by
      have hv : ValidMSB T.b (Wseq t) :=
        revAddWord_iterate_valid hV.1 (hV.2.2.2.2.2.2.1 m hspec.1) (rot + t)
      rwa [hb10] at hv
    have hWseq_step : ∀ t, Wseq (t + 1) = revAddWord 10 (Wseq t) := fun t => by
      dsimp only [Wseq]; rw [Nat.add_succ, Function.iterate_succ_apply', hb10]
    have hov_map : (List.range 11).map (fun t => stepOverflow 10 (Wseq t) == 1) = base10P11Ov := by
      rw [← hov_eq]
      dsimp only [ovRot]
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp only [List.getElem_map, List.getElem_range]
      rw [← hb10, hspec.2.2.2.1 i (by simpa using hi1)]
    rcases hspec.2.2.2.2.1 with ⟨cols_m, hne_m, hwalk_m, hhit_m⟩
    rw [hb10] at hwalk_m hhit_m
    have hphs_k : (trajOuterState 10 11 Wseq kStar).phases =
        (junctionRootState 10 base10P11Ov base10P11ABits 0).phases := by
      simpa only [Wseq, hb10] using
        (hCert.outer_p11_unique ovRot hmem_neck cols_m _ hne_m hwalk_m hhit_m).2
    have hW0_eq : Wseq 0 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) m :=
      hspec.2.1.trans (congrArg (fun X => evalSegs X m) hW_eq)
    have hWp_eq : Wseq 11 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) (m + 1) := by
      rw [← hΔ1]; exact hspec.2.2.1.trans (congrArg (fun X => evalSegs X (m + Δ)) hW_eq)
    have hp11_u0 : 9 * (if base10P11ABits.getLastD false then 1 else 0) = 9 := by decide
    have hp11_v0 : 9 - 9 * (if base10P11ABits.getLastD false then 1 else 0) = 0 := by decide
    rcases extract_junction_walk_dbuf1 (p := 11) (J := 5) (ov := base10P11Ov)
      (aBits := base10P11ABits) (by decide) hov_map hWseq_val hWseq_step (hW_eq ▸ hcan)
      hpre hsuf hsL_pos hsR_pos hmin1 hW0_eq hWp_eq hpLen_le hqLen_le hm_th hm_big hphs_k
      (by rw [hp11_u0]; exact hsL_dig)
      (by rw [hp11_v0]; exact hsR_dig)
      (by rw [hp11_v0, hp11_u0]; exact p11_root_props.2.2.2.1)
      (by rw [hp11_v0, hp11_u0]; exact p11_root_props.2.2.2.2.1)
      with ⟨cols, _, hlen5, hwalk⟩
    have htree := base10_p11_p12_junction_trees_verified.1.2
    have hlt := junctionTreeEndTrueFast10_no_long_walk
      (ovPre := [false,false,false,false,true,true,true,false,false,false])
      5 (by decide) htree hwalk
    omega
  · have hmid0 : ∀ s ∈ mid, s.slope = 0 := totalSlope_eq_zero_iff.mp hmid_sl0
    let m := max M₀ (max (wordThresh W)
      (kStar + (evalSegs pre 0).length + (evalSegs mid 0).length +
       (evalSegs suf.reverse 0).length + 2 * B + 20))
    have hm_M0 : M₀ ≤ m := le_max_left _ _
    have hm_th : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) ≤ m := by
      rw [← hW_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_big : kStar + (evalSegs pre 0).length + (evalSegs mid 0).length +
        (evalSegs suf.reverse 0).length + 2 * B + 20 ≤ m :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hspec := hM₀ m hm_M0
    let Wseq := fun t => (revAddWord T.b)^[rot + t] (T.evalWord m)
    have hWseq_val : ∀ t, ValidMSB 10 (Wseq t) := fun t => by
      have hv : ValidMSB T.b (Wseq t) :=
        revAddWord_iterate_valid hV.1 (hV.2.2.2.2.2.2.1 m hspec.1) (rot + t)
      rwa [hb10] at hv
    have hWseq_step : ∀ t, Wseq (t + 1) = revAddWord 10 (Wseq t) := fun t => by
      dsimp only [Wseq]; rw [Nat.add_succ, Function.iterate_succ_apply', hb10]
    have hov_map : (List.range 11).map (fun t => stepOverflow 10 (Wseq t) == 1) = base10P11Ov := by
      rw [← hov_eq]
      dsimp only [ovRot]
      apply List.ext_getElem (by simp)
      intro i hi1 _
      simp only [List.getElem_map, List.getElem_range]
      rw [← hb10, hspec.2.2.2.1 i (by simpa using hi1)]
    rcases hspec.2.2.2.2.1 with ⟨cols_m, hne_m, hwalk_m, hhit_m⟩
    rw [hb10] at hwalk_m hhit_m
    have hphs_k : (trajOuterState 10 11 Wseq kStar).phases =
        (junctionRootState 10 base10P11Ov base10P11ABits 0).phases := by
      simpa only [Wseq, hb10] using
        (hCert.outer_p11_unique ovRot hmem_neck cols_m _ hne_m hwalk_m hhit_m).2
    have hW0_eq : Wseq 0 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) m :=
      hspec.2.1.trans (congrArg (fun X => evalSegs X m) hW_eq)
    have hW11_eq : Wseq 11 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) (m + Δ) :=
      hspec.2.2.1.trans (congrArg (fun X => evalSegs X (m + Δ)) hW_eq)
    rcases extract_center_hit_dbuf2 hov_map hWseq_val hWseq_step (hW_eq ▸ hcan)
      hpre hmid0 hsuf hsL_pos hsR_pos hsL_Δ hsR_Δ hW0_eq hW11_eq hpLen_le hqLen_le hm_th hm_big
      hphs_k hsL_dig hsR_dig with ⟨cols, stEnd, hwalk, hhit⟩
    have hfalse := hCert.p11_center_empty cols stEnd hwalk
    rw [hhit] at hfalse; simp at hfalse

private theorem base10_p12_nogo_of_certs (hCert : HighStateAutomatonCerts10Spec)
    {T : KRunTemplate} {Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes 12 Δ) : False := by
  have heven10 : Even T.b := by rw [hb10]; exact ⟨5, rfl⟩
  rcases exists_canon_rotation_of_base10 hV hb10 hCl (by decide) with ⟨rot, hrot_lt, hmem_neck, hcnt⟩
  rcases outer_rotation_soundness_strong hV hCl heven10 rot hrot_lt with
    ⟨M₀, kStar, hL_W, hL_Wr, hM₀⟩
  let ovRot := (List.range 12).map (fun t => T.overflowBit ((rot + t) % 12) == 1)
  let W := symWordIter T.b rot T.canonSegs
  have hcan : IsCanonicalWord 10 W := by
    have hc : IsCanonicalWord T.b W := (symWordIter_spec hV.1 rot hV.canonSegs_canonical).1
    rwa [hb10] at hc
  have hsl_W : totalSlope W = totalSlope T.canonSegs :=
    (symWordIter_spec hV.1 rot hV.canonSegs_canonical).2.1
  have hsl_pos : 0 < totalSlope W := hsl_W ▸ hV.totalSlope_pos
  have hM0_spec := hM₀ M₀ (le_refl M₀)
  rcases hM0_spec.2.2.2.2.1 with ⟨cols0, hne0, hwalk0, hhit0⟩
  rw [hb10] at hwalk0 hhit0
  rcases hCert.outer_p12_unique ovRot hmem_neck cols0 _ hne0 hwalk0 hhit0 with
    ⟨hov_eq, aBits0, haBits0, hphs0_raw⟩
  have hcnt3 : totalSlope W * Δ = 3 := by
    have h3 : base10P12Ov.count true = 3 := by decide
    rw [hsl_W, ← hcnt]
    change ovRot.count true = 3
    rw [hov_eq, h3]
  have hne_fg : firstGrow W ≠ lastGrow W := by
    have hprops0 := p12_root_props haBits0
    have hphs0 : (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases =
        (junctionRootState 10 base10P12Ov aBits0 0).phases := by
      rw [hb10]; exact hphs0_raw
    have hlen0 : (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length = 12 := by
      rw [hphs0]; exact hprops0.1
    have h0_lt : 0 < (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length := by
      omega
    have h11_lt : 11 < (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases.length := by
      omega
    have hget0 : (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[0]'h0_lt =
        (junctionRootState 10 base10P12Ov aBits0 0).phases.getD 0 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h0_lt, hphs0]
    have hget11 : (trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[11]'h11_lt =
        (junctionRootState 10 base10P12Ov aBits0 0).phases.getD 11 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h11_lt, hphs0]
    have huv : T.outerFirstDigit rot =
        (T.b - 1) * ((trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[11]'h11_lt).a ∧
        T.outerLastDigit rot =
        (T.b - 1) * (1 - ((trajOuterState T.b 12 (fun t => (revAddWord T.b)^[rot + t] (T.evalWord M₀)) kStar).phases[11]'h11_lt).a) :=
      hM0_spec.2.2.2.2.2 h0_lt h11_lt (by rw [hget0]; exact hprops0.2.1)
    rw [hget11, hb10, show 10 - 1 = 9 by rfl, hprops0.2.2.1, hprops0.2.2.2.1] at huv
    intro heq
    have h1 : T.outerFirstDigit rot = T.outerLastDigit rot := by
      unfold KRunTemplate.outerFirstDigit KRunTemplate.outerLastDigit
      exact congrArg (fun o => o.getD 0) heq
    cases aBits0.getLastD false <;> simp at huv <;> omega
  rcases canonical_split_outer_runs hsl_pos hne_fg with
    ⟨pre, mid, suf, sL, sR, hW_eq, hpre, hsuf, hsL_pos, hsR_pos, hfg_W, hlg_W, hts_W⟩
  have hΔ1 : Δ = 1 := by
    rw [hts_W] at hcnt3
    have h2 : 2 * Δ ≤ (sL.slope + totalSlope mid + sR.slope) * Δ :=
      Nat.mul_le_mul_right Δ (by omega)
    have := hCl.2.1; omega
  have hmin1 : min sL.slope sR.slope = 1 := by
    rw [hts_W, hΔ1] at hcnt3; omega
  have hpLen_le : (evalSegs pre 0).length ≤ kStar := by
    have h1 : W = pre ++ sL :: (mid ++ [sR] ++ suf) := by rw [hW_eq]; simp [List.append_assoc]
    have hl := leadConstBound_prefix_zero (rest := mid ++ [sR] ++ suf) hpre hsL_pos
    rw [← h1] at hl
    have hL_W' : leadConstBound W ≤ kStar := hL_W
    rw [hl] at hL_W'
    exact hL_W'
  have hqLen_le : (evalSegs suf.reverse 0).length ≤ kStar := by
    have hsufR : ∀ s ∈ suf.reverse, s.slope = 0 := fun s hs => hsuf s (List.mem_reverse.mp hs)
    have h1 : W.reverse = suf.reverse ++ sR :: (mid.reverse ++ [sL] ++ pre.reverse) := by
      rw [hW_eq]; simp
    have hl := leadConstBound_prefix_zero (rest := mid.reverse ++ [sL] ++ pre.reverse) hsufR hsR_pos
    rw [← h1] at hl
    have hL_Wr' : leadConstBound W.reverse ≤ kStar := hL_Wr
    rw [hl] at hL_Wr'
    exact hL_Wr'
  let B := (max 0 (-sL.const)).toNat + (max 0 sL.const).toNat +
           (max 0 (-sR.const)).toNat + (max 0 sR.const).toNat
  let m := max M₀ (max (wordThresh W + 6)
    (kStar + (evalSegs pre 0).length + (evalSegs suf.reverse 0).length + 4 + 2 * B + 20))
  have hm_M0 : M₀ ≤ m := le_max_left _ _
  have hm_th : wordThresh (pre ++ [sL] ++ mid ++ [sR] ++ suf) + (4 + 2) ≤ m := by
    rw [← hW_eq]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_big : kStar + (evalSegs pre 0).length + (evalSegs suf.reverse 0).length + 4 +
      2 * B + 20 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hspec := hM₀ m hm_M0
  let Wseq := fun t => (revAddWord T.b)^[rot + t] (T.evalWord m)
  have hWseq_val : ∀ t, ValidMSB 10 (Wseq t) := fun t => by
    have hv : ValidMSB T.b (Wseq t) :=
      revAddWord_iterate_valid hV.1 (hV.2.2.2.2.2.2.1 m hspec.1) (rot + t)
    rwa [hb10] at hv
  have hWseq_step : ∀ t, Wseq (t + 1) = revAddWord 10 (Wseq t) := fun t => by
    dsimp only [Wseq]; rw [Nat.add_succ, Function.iterate_succ_apply', hb10]
  have hov_map : (List.range 12).map (fun t => stepOverflow 10 (Wseq t) == 1) = base10P12Ov := by
    rw [← hov_eq]
    dsimp only [ovRot]
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [← hb10, hspec.2.2.2.1 i (by simpa using hi1)]
  rcases hspec.2.2.2.2.1 with ⟨cols_m, hne_m, hwalk_m, hhit_m⟩
  rw [hb10] at hwalk_m hhit_m
  rcases (hCert.outer_p12_unique ovRot hmem_neck cols_m _ hne_m hwalk_m hhit_m).2 with
    ⟨aBits, haBits, hphs_k_raw⟩
  have hphs_k : (trajOuterState 10 12 Wseq kStar).phases =
      (junctionRootState 10 base10P12Ov aBits 0).phases := by
    simpa only [Wseq, hb10] using hphs_k_raw
  have hprops := p12_root_props haBits
  have huv_m : sL.digit = 9 * (if aBits.getLastD false then 1 else 0) ∧
      sR.digit = 9 - 9 * (if aBits.getLastD false then 1 else 0) := by
    have hphs_tb : (trajOuterState T.b 12 Wseq kStar).phases =
        (junctionRootState 10 base10P12Ov aBits 0).phases := by
      simpa only [Wseq, hb10] using hphs_k_raw
    have hlen_m : (trajOuterState T.b 12 Wseq kStar).phases.length = 12 := by
      rw [hphs_tb]; exact hprops.1
    have h0_lt : 0 < (trajOuterState T.b 12 Wseq kStar).phases.length := by omega
    have h11_lt : 11 < (trajOuterState T.b 12 Wseq kStar).phases.length := by omega
    have hget0 : (trajOuterState T.b 12 Wseq kStar).phases[0]'h0_lt =
        (junctionRootState 10 base10P12Ov aBits 0).phases.getD 0 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h0_lt, hphs_tb]
    have hget11 : (trajOuterState T.b 12 Wseq kStar).phases[11]'h11_lt =
        (junctionRootState 10 base10P12Ov aBits 0).phases.getD 11 ⟨0, 0, 0⟩ := by
      rw [← getD_eq_getElem_of_lt _ ⟨0, 0, 0⟩ h11_lt, hphs_tb]
    have huv : T.outerFirstDigit rot =
        (T.b - 1) * ((trajOuterState T.b 12 Wseq kStar).phases[11]'h11_lt).a ∧
        T.outerLastDigit rot =
        (T.b - 1) * (1 - ((trajOuterState T.b 12 Wseq kStar).phases[11]'h11_lt).a) :=
      hspec.2.2.2.2.2 h0_lt h11_lt (by
        change ((trajOuterState T.b 12 Wseq kStar).phases[0]'h0_lt).a ≠
          ((trajOuterState T.b 12 Wseq kStar).phases[0]'h0_lt).c
        rw [hget0]; exact hprops.2.1)
    rw [hget11, hb10, show 10 - 1 = 9 by rfl, hprops.2.2.1, hprops.2.2.2.1] at huv
    have h1 : T.outerFirstDigit rot = sL.digit := by
      unfold KRunTemplate.outerFirstDigit; change (firstGrow W).getD 0 = sL.digit; rw [hfg_W]; rfl
    have h2 : T.outerLastDigit rot = sR.digit := by
      unfold KRunTemplate.outerLastDigit; change (lastGrow W).getD 0 = sR.digit; rw [hlg_W]; rfl
    exact ⟨h1.symm.trans huv.1, h2.symm.trans huv.2⟩
  have hW0_eq : Wseq 0 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) m :=
    hspec.2.1.trans (congrArg (fun X => evalSegs X m) hW_eq)
  have hWp_eq : Wseq 12 = evalSegs (pre ++ [sL] ++ mid ++ [sR] ++ suf) (m + 1) := by
    rw [← hΔ1]; exact hspec.2.2.1.trans (congrArg (fun X => evalSegs X (m + Δ)) hW_eq)
  rcases extract_junction_walk_dbuf1 (p := 12) (J := 4) (ov := base10P12Ov) (aBits := aBits)
    (by decide) hov_map hWseq_val hWseq_step (hW_eq ▸ hcan)
    hpre hsuf hsL_pos hsR_pos hmin1 hW0_eq hWp_eq hpLen_le hqLen_le hm_th hm_big hphs_k
    huv_m.1 huv_m.2 hprops.2.2.2.2.1 hprops.2.2.2.2.2 with ⟨cols, _, hlen4, hwalk⟩
  have htree := (base10_p11_p12_junction_trees_verified.2 aBits haBits).2
  have hlen_phs : (junctionRootState 10 base10P12Ov aBits 1).phases.length = 12 := hprops.1
  have hlt := junctionTreeEndTrueFast10_no_long_walk
    (ovPre := [false,false,false,true,false,false,false,true,false,false,false])
    4 hlen_phs htree hwalk
  omega

/-- **Theorem 4 Master All-Width Base-10 `k`-Run No-Go (`base10_no_krun_template_le_15`,
`m1-report.md` §3 & Shadow `as4` Theorem 4)**:
The proof uses the unconditional exclusions at `p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`
and the carry budget `2Λ ≤ p`. It assumes `HighStateAutomatonCerts10Spec` for the remaining
periods. At periods 11 and 12, `outer_p11_unique` and `outer_p12_unique` select the rotated
streams for `extract_junction_walk_dbuf1` and the strict trees. Only period 11 uses
`extract_center_hit_dbuf2` and `p11_center_empty`. At periods 8, 14 and 15 it uses
`outer_p8_p14_p15_empty`. Under these hypotheses, **NO** valid closed Base-10 `k`-run (`k ≥ 1`) periodic Lychrel
template exists for **ANY** period `1 ≤ p ≤ 15`, **ANY** positive slope vector `(c_1, ..., c_k)`,
**ANY** `Δ ≥ 1`, and **ALL** finite blocks `A_0, ..., A_k` of **arbitrary unbounded lengths**! -/
theorem base10_no_krun_template_le_15 (hCert : HighStateAutomatonCerts10Spec)
    {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ)
    (hp15 : p ≤ 15) : False := by
  have hp1 : 1 ≤ p := hCl.1
  by_cases hsmall : p ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10, 13} : Finset ℕ)
  · exact base10_no_krun_small_tree_periods hV hb10 hCl hsmall
  · have hp_rem : p ∈ ({8, 14, 15} : Finset ℕ) ∨ p = 11 ∨ p = 12 := by
      interval_cases p <;> simp at hsmall ⊢
    rcases hp_rem with hp81415 | rfl | rfl
    · have hp2 : 2 ≤ p := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp81415
        rcases hp81415 with rfl | rfl | rfl <;> decide
      rcases exists_canon_rotation_of_base10 hV hb10 hCl hp2 with ⟨rot, hrot_lt, hmem_neck, _⟩
      have heven10 : Even T.b := by rw [hb10]; exact ⟨5, rfl⟩
      rcases outer_rotation_soundness hV hCl heven10 rot hrot_lt with ⟨cols, stEnd, hne_c, hwalk, hhit⟩
      rw [hb10] at hwalk hhit
      have hfalse := hCert.outer_p8_p14_p15_empty p hp81415 _ hmem_neck cols stEnd hne_c hwalk
      rw [hhit] at hfalse; simp at hfalse
    · exact base10_p11_nogo_of_certs hCert hV hb10 hCl
    · exact base10_p12_nogo_of_certs hCert hV hb10 hCl

end LychrelBase10NoGo
