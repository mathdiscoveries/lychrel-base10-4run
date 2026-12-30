/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Shared Specification Definitions (`LychrelBase10NoGo.Defs`)

Copy of the specification definitions, structures, inductives, and abbreviations from
`Challenge.lean`, the same up to whitespace and comments (identical public imports,
`@[expose] public section`, namespace scope, and declaration order) so that Palomar
Comparator kernel-`Expr` checks match `Challenge.lean` and `Solution.lean` identically.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. Base-`b` Reverse-and-Add Semantics & Unfolded `k`-Run Templates -/

/-- Base-`b` digit reversal of `n : ℕ` via `Nat.digits b` and `Nat.ofDigits b`. -/
def revNat (b n : ℕ) : ℕ :=
  Nat.ofDigits b (Nat.digits b n).reverse

/-- Single reverse-and-add step in base `b`: `R_b(n) = n + rev_b(n)`. -/
def revAddStep (b n : ℕ) : ℕ :=
  n + revNat b n

/-- A natural number `n` is a base-`b` palindrome iff its canonical base-`b` digit expansion
equals its own reversal. -/
def IsPalindromeNat (b n : ℕ) : Prop :=
  (Nat.digits b n).reverse = Nat.digits b n

/-- A natural number `n` is a base-`b` Lychrel number if no iterate `(revAddStep b)^[t] n`
(`t ≥ 0`) is a base-`b` palindrome. -/
def IsLychrelNat (b n : ℕ) : Prop :=
  ∀ t : ℕ, ¬ IsPalindromeNat b ((revAddStep b)^[t] n)

/-- Evaluate a most-significant-digit-first base-`b` digit list to `ℕ`. -/
def ofDigitsMSB (b : ℕ) (ds : List ℕ) : ℕ :=
  Nat.ofDigits b ds.reverse

/-- Canonical validity of a non-empty most-significant-digit-first base-`b` digit word:
non-empty, every digit `< b`, and nonzero leading digit. -/
def ValidMSB (b : ℕ) (ds : List ℕ) : Prop :=
  ds ≠ [] ∧ (∀ d ∈ ds, d < b) ∧ ds.head? ≠ some 0

/-- Column-by-column base-`b` addition of two equal-length LSB-first digit lists with incoming
carry `c`, returning `(sumDigitsLSB, carryOut)`. -/
def addLSBAux (b : ℕ) : List ℕ → List ℕ → ℕ → List ℕ × ℕ
  | [], [], c => ([], c)
  | a :: as, d :: ds, c =>
    let s := a + d + c
    let res := addLSBAux b as ds (s / b)
    (s % b :: res.1, res.2)
  | _, _, c => ([], c)

/-- Finalize `(sumLSB, carry)` into an MSB-first base-`b` digit word. -/
def finishMSB : List ℕ × ℕ → List ℕ
  | (sumLSB, 0) => sumLSB.reverse
  | (sumLSB, c + 1) => (c + 1) :: sumLSB.reverse

/-- Pure digit-word reverse-and-add on an MSB-first base-`b` digit list `ds`. -/
def revAddWord (b : ℕ) (ds : List ℕ) : List ℕ :=
  finishMSB (addLSBAux b ds.reverse ds 0)

/-- Overflow indicator `λ ∈ {0, 1}` of a single reverse-and-add step on `ds`. -/
def stepOverflow (b : ℕ) (ds : List ℕ) : ℕ :=
  (addLSBAux b ds.reverse ds 0).2

/-- Self-addition steady-state digit map `f_b(d) = (2d + 1_{2d ≥ b}) mod b` from Theorem 1. -/
def symDigitMap (b d : ℕ) : ℕ :=
  (2 * d + if b ≤ 2 * d then 1 else 0) % b

/-- A single affine digit-run segment `digit^{slope * m + const}`. -/
structure Seg where
  digit : ℕ
  slope : ℕ
  const : ℤ
  deriving DecidableEq, Repr

/-- Signed affine length of `s` at parameter `m`. -/
def Seg.lenInt (s : Seg) (m : ℕ) : ℤ :=
  (s.slope : ℤ) * (m : ℤ) + s.const

/-- Concrete digit expansion of segment `s` at parameter `m`. -/
def Seg.eval (s : Seg) (m : ℕ) : List ℕ :=
  List.replicate (s.lenInt m).toNat s.digit

/-- Instantiate a list of segments at parameter `m`. -/
def evalSegs : List Seg → ℕ → List ℕ
  | [], _ => []
  | s :: ss, m => s.eval m ++ evalSegs ss m

/-- First positive-slope run digit (MSD-nearest growing run) of a segment word. -/
def firstGrow : List Seg → Option ℕ
  | [] => none
  | s :: ss => if 0 < s.slope then some s.digit else firstGrow ss

/-- Last positive-slope run digit (LSD-nearest growing run) of a segment word. -/
def lastGrow (W : List Seg) : Option ℕ :=
  firstGrow W.reverse

/-- Paired segment `(dLo, dHi, slope, const)` produced by co-refining two segment lists. -/
structure PairedSeg where
  dLo : ℕ
  dHi : ℕ
  slope : ℕ
  const : ℤ
  deriving DecidableEq, Repr

/-- Convert a concrete digit word `blk` into unit-length constant segments. -/
def blockToSegs : List ℕ → List Seg
  | [] => []
  | d :: ds => ⟨d, 0, 1⟩ :: blockToSegs ds

/-- Build the raw MSB-first segment list `A_0 d_1^{c_1 m + e_1} A_1 ... d_k^{c_k m + e_k} A_k`. -/
def buildTemplateSegs :
    (k : ℕ) → (Fin (k + 1) → List ℕ) → (Fin k → ℕ) → (Fin k → ℕ) → (Fin k → ℤ) → List Seg
  | 0, blocks, _, _, _ => blockToSegs (blocks 0)
  | k + 1, blocks, runDigit, slope, offset =>
    blockToSegs (blocks 0) ++
      [⟨runDigit 0, slope 0, offset 0⟩] ++
      buildTemplateSegs k (fun i => blocks i.succ) (fun j => runDigit j.succ)
        (fun j => slope j.succ) (fun j => offset j.succ)

/-- Exact unfolded 1-parameter `k`-run (`k ≥ 1`) periodic reverse-and-add template. -/
structure KRunTemplate where
  b : ℕ
  k : ℕ
  m0 : ℕ
  blocks : Fin (k + 1) → List ℕ
  runDigit : Fin k → ℕ
  slope : Fin k → ℕ
  offset : Fin k → ℤ

/-- Raw segment representation of `T`. -/
def KRunTemplate.toRawSegs (T : KRunTemplate) : List Seg :=
  buildTemplateSegs T.k T.blocks T.runDigit T.slope T.offset

/-- Concrete MSB-first digit word `W_0(m)` instantiated at `m : ℕ`. -/
def KRunTemplate.evalWord (T : KRunTemplate) (m : ℕ) : List ℕ :=
  evalSegs T.toRawSegs m

/-- Concrete natural-number value `val_b(W_0(m))` instantiated at `m : ℕ`. -/
def KRunTemplate.evalNat (T : KRunTemplate) (m : ℕ) : ℕ :=
  ofDigitsMSB T.b (T.evalWord m)

/-- Validity predicate for a non-degenerate `k`-run template: base `b ≥ 2`, `k ≥ 1`, valid
digits `< b`, strictly positive slopes `c_j ≥ 1`, non-negative run exponents and canonical
`ValidMSB` words for all `m ≥ m_0`, and maximal coalesced runs. -/
def KRunTemplate.Valid (T : KRunTemplate) : Prop :=
  2 ≤ T.b ∧
  1 ≤ T.k ∧
  (∀ i : Fin (T.k + 1), ∀ d ∈ T.blocks i, d < T.b) ∧
  (∀ j : Fin T.k, T.runDigit j < T.b) ∧
  (∀ j : Fin T.k, 1 ≤ T.slope j) ∧
  (∀ m ≥ T.m0, ∀ j : Fin T.k, 0 ≤ (T.slope j : ℤ) * (m : ℤ) + T.offset j) ∧
  (∀ m ≥ T.m0, ValidMSB T.b (T.evalWord m)) ∧
  (∀ j : Fin T.k, (T.blocks j.castSucc).getLast? ≠ some (T.runDigit j)) ∧
  (∀ j : Fin T.k, (T.blocks j.succ).head? ≠ some (T.runDigit j)) ∧
  (∀ (i : ℕ) (hi : i + 1 < T.k),
    T.blocks ⟨i + 1, Nat.lt_succ_of_lt hi⟩ = [] →
      T.runDigit ⟨i, Nat.lt_of_succ_lt hi⟩ ≠ T.runDigit ⟨i + 1, hi⟩)

/-- Period-`p` closure with parameter growth `Δ ≥ 1`:
`R_b^p(val_b(W_0(m))) = val_b(W_0(m + Δ))` for all `m ≥ m_0`. -/
def KRunTemplate.Closes (T : KRunTemplate) (p Δ : ℕ) : Prop :=
  1 ≤ p ∧ 1 ≤ Δ ∧ ∀ m ≥ T.m0, (revAddStep T.b)^[p] (T.evalNat m) = T.evalNat (m + Δ)

/-- Full Lychrel template specification: valid, closes in `p` steps with shift `Δ`, and
avoids palindromes across all phases `0 ≤ t < p` for all `m ≥ m_0`. -/
def KRunTemplate.IsLychrelTemplate (T : KRunTemplate) (p Δ : ℕ) : Prop :=
  T.Valid ∧
  T.Closes p Δ ∧
  ∀ m ≥ T.m0, ∀ t < p, ¬ IsPalindromeNat T.b ((revAddStep T.b)^[t] (T.evalNat m))

/-! ## 2. Structural-Fuel Symbolic Step & Outermost-Run Projections -/

/-- Structural-fuel pure-`Bool` co-refinement of two segment lists. -/
def coRefineFuel : ℕ → List Seg → List Seg → List PairedSeg
  | 0, _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | fuel + 1, x :: xs, y :: ys =>
    if Nat.beq x.slope y.slope && (x.const == y.const) then
      ⟨x.digit, y.digit, x.slope, x.const⟩ :: coRefineFuel fuel xs ys
    else if decide (x.slope < y.slope) || (Nat.beq x.slope y.slope && decide (x.const < y.const)) then
      ⟨x.digit, y.digit, x.slope, x.const⟩ ::
        coRefineFuel fuel xs (⟨y.digit, y.slope - x.slope, y.const - x.const⟩ :: ys)
    else
      ⟨x.digit, y.digit, y.slope, y.const⟩ ::
        coRefineFuel fuel (⟨x.digit, x.slope - y.slope, x.const - y.const⟩ :: xs) ys

/-- Coalesce a single segment onto the front of a segment list. -/
def insertSegB (s : Seg) : List Seg → List Seg
  | [] => if Nat.beq s.slope 0 && decide (s.const ≤ 0) then [] else [s]
  | t :: ts =>
    if Nat.beq s.slope 0 && decide (s.const ≤ 0) then t :: ts
    else if Nat.beq s.digit t.digit then
      ⟨s.digit, s.slope + t.slope, s.const + t.const⟩ :: ts
    else s :: t :: ts

/-- Canonicalize a segment list by dropping zero segments and coalescing adjacent equal digits. -/
def coalesceSegsB : List Seg → List Seg
  | [] => []
  | s :: ss => insertSegB s (coalesceSegsB ss)

/-- Symbolic LSB addition on a single `PairedSeg` with incoming carry `c`. -/
def symAddOneB (b : ℕ) (p : PairedSeg) (c : ℕ) : List Seg × ℕ :=
  let s := p.dLo + p.dHi
  if Nat.beq s (b - 1) then
    ([⟨(b - 1) * (1 - c), p.slope, p.const⟩], c)
  else if decide (s < b - 1) then
    ([⟨s + c, 0, 1⟩, ⟨s, p.slope, p.const - 1⟩], 0)
  else
    ([⟨s + c - b, 0, 1⟩, ⟨s + 1 - b, p.slope, p.const - 1⟩], 1)

/-- Symbolic LSB addition across a list of paired segments. -/
def symAddPairedB (b : ℕ) : List PairedSeg → ℕ → List Seg × ℕ
  | [], c => ([], c)
  | p :: ps, c =>
    let r₁ := symAddOneB b p c
    let r₂ := symAddPairedB b ps r₁.2
    (r₁.1 ++ r₂.1, r₂.2)

/-- Iterate symbolic reverse-and-add `t` times via structural fuel recursion. -/
def symWordIterFast (b : ℕ) : ℕ → List Seg → List Seg
  | 0, W => W
  | t + 1, W =>
    let ps := coRefineFuel (2 * W.length) W.reverse W
    let r := symAddPairedB b ps 0
    let top := if Nat.beq r.2 0 then [] else [⟨1, 0, 1⟩]
    symWordIterFast b t (coalesceSegsB (top ++ r.1.reverse))

/-- Structural-recursion MSD-nearest (`u_t`) canonical positive-slope run digit of `T` at
phase `t`. -/
def KRunTemplate.outerFirstDigitFast (T : KRunTemplate) (t : ℕ) : ℕ :=
  (firstGrow (symWordIterFast T.b t (coalesceSegsB T.toRawSegs))).getD 0

/-- Structural-recursion LSD-nearest (`v_t`) canonical positive-slope run digit of `T` at
phase `t`. -/
def KRunTemplate.outerLastDigitFast (T : KRunTemplate) (t : ℕ) : ℕ :=
  (lastGrow (symWordIterFast T.b t (coalesceSegsB T.toRawSegs))).getD 0

/-! ## 3. Space-Time SFT Definitions (Theorem 2) -/

/-- Inter-column carry state across one 2-phase block `(2j, 2j+1)` at column depth `d`. -/
structure Tau2Phase where
  aEv : ℕ
  cEv : ℕ
  pEv : ℕ
  aOd : ℕ
  cOd : ℕ
  deriving DecidableEq, Repr

/-- Exterior boundary carry state `τ^(0) = (0, 1, 1, 0, 0)` at column depth `d = 0` for
`λ = (1, 0)^r`. -/
def tau0Init : Tau2Phase :=
  ⟨0, 1, 1, 0, 0⟩

/-- Exact 2-phase column transition relation `Step2PhaseRel b τIn uCur uNxt τOut`. -/
def Step2PhaseRel (b : ℕ) (τIn : Tau2Phase) (uCur uNxt : ℕ × ℕ) (τOut : Tau2Phase) : Prop :=
  uCur.1 < b ∧ uCur.2 < b ∧
  let s0 := uCur.1 + uCur.2
  let lo1 := (s0 + τIn.aEv) % b
  let naEv := (s0 + τIn.aEv) / b
  let hi1 := τIn.pEv
  let s1 := hi1 + lo1
  let lo2 := (s1 + τIn.aOd) % b
  let naOd := (s1 + τIn.aOd) / b
  ∃ ce ≤ 1, ∃ co ≤ 1,
    (s0 + ce) / b = τIn.cEv ∧
    (s1 + co) / b = τIn.cOd ∧
    uNxt = ((s1 + co) % b, lo2) ∧
    τOut = ⟨naEv, ce, (s0 + ce) % b, naOd, co⟩

/-- 1-column, 2-column, and 3-column unfolded digit-pair vertex types. -/
abbrev P0Vert := ℕ × ℕ
abbrev P1Vert := (ℕ × ℕ) × (ℕ × ℕ)
abbrev P2Vert := (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

/-- Exact 1-column SFT edge relation `P_0` (`1 ≤ u.1` and `1 ≤ v.1` for nonzero MSB digits). -/
def P0Edge (b : ℕ) (u v : P0Vert) (τ1 : Tau2Phase) : Prop :=
  1 ≤ u.1 ∧ 1 ≤ v.1 ∧ Step2PhaseRel b tau0Init u v τ1

/-- Exact 2-column SFT edge relation `P_1`. -/
def P1Edge (b : ℕ) (u v : P1Vert) (τ2 : Tau2Phase) : Prop :=
  ∃ τ1, P0Edge b u.1 v.1 τ1 ∧ Step2PhaseRel b τ1 u.2 v.2 τ2

/-- Exact 3-column SFT edge relation `P_2` over all `b^6` 3-column digit-pair tuples. -/
def P2Edge (b : ℕ) (u v : P2Vert) : Prop :=
  ∃ τ2, P1Edge b (u.1, u.2.1) (v.1, v.2.1) τ2 ∧
    ∃ τ3, Step2PhaseRel b τ2 u.2.2 v.2.2 τ3

/-- A periodic closed walk of period `r ≥ 1` in the 3-column SFT `P_2`. -/
def IsClosedP2Walk (b r : ℕ) (γ : ℕ → P2Vert) : Prop :=
  1 ≤ r ∧ (∀ j, γ (j + r) = γ j) ∧ ∀ j, P2Edge b (γ j) (γ (j + 1))

/-- The four 3-column vertices of the unique surviving Base-10 directed 4-cycle on `(1, 0)^r`. -/
def base10SFTCycle0 : P2Vert := ((9, 8), (3, 2), (0, 0))
def base10SFTCycle1 : P2Vert := ((9, 8), (3, 3), (5, 6))
def base10SFTCycle2 : P2Vert := ((9, 8), (4, 4), (8, 9))
def base10SFTCycle3 : P2Vert := ((9, 8), (7, 6), (7, 7))

def base10SFTCycleAt (k : ℕ) : P2Vert :=
  match k % 4 with
  | 0 => base10SFTCycle0
  | 1 => base10SFTCycle1
  | 2 => base10SFTCycle2
  | _ => base10SFTCycle3

/-- The two explicit self-looping Base-6 3-column vertices. -/
def base6SelfLoopA : P2Vert := ((5, 4), (2, 1), (2, 2))
def base6SelfLoopB : P2Vert := ((5, 4), (2, 1), (2, 3))

/-! ## 4. Mod-9 Inner-Block Charge & Slope Definitions (Theorem 3) -/

/-- Sum of digits modulo `9`. -/
def digitSumMod9 (ds : List ℕ) : ZMod 9 :=
  (ds.sum : ZMod 9)

/-- A `k`-run template `T` is a Base-10 `OUTER_PROP` template (`k ≥ 2`) if `T.b = 10`, `2 ≤ T.k`,
and its outermost growing run digits `{d_1, d_k}` equal `{0, 9}`. -/
def KRunTemplate.IsOuterProp10 (T : KRunTemplate) : Prop :=
  T.b = 10 ∧
  ∃ hk : 2 ≤ T.k,
    let i0 : Fin T.k := ⟨0, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt Nat.zero_lt_one) hk⟩
    let ik : Fin T.k := ⟨T.k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt Nat.zero_lt_one) hk) Nat.zero_lt_one⟩
    (T.runDigit i0 = 0 ∧ T.runDigit ik = 9) ∨ (T.runDigit i0 = 9 ∧ T.runDigit ik = 0)

/-- Natural-number inner growing digit-sum slope `∑_{j=2}^{k-1} c_j d_j` (`0 < j < k - 1` in
`0`-based indexing). -/
def KRunTemplate.innerSlopeNat (T : KRunTemplate) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin T.k => 0 < j.1 ∧ j.1 + 1 < T.k),
    T.slope j * T.runDigit j

/-- Inner growing digit-sum slope `μ := ∑_{j=2}^{k-1} c_j d_j mod 9` in `ZMod 9`. -/
def KRunTemplate.innerSlopeMod9 (T : KRunTemplate) : ZMod 9 :=
  (T.innerSlopeNat : ZMod 9)

/-- Exterior carry-charge modulo 9 (`∑_{t=0}^{p-1} 2^{p-1-t} * (2 a_t - 1) mod 9`). -/
def exteriorCarryChargeMod9 (p aMask : ℕ) : ZMod 9 :=
  ∑ t ∈ Finset.range p,
    (2 : ZMod 9) ^ (p - 1 - t) *
      (2 * (((aMask >>> t) &&& 1 : ℕ) : ZMod 9) - 1)

/-! ## 5. Universal Carry-Transducer & Positive-Control Definitions (Theorem 4) -/

/-- Per-phase carry/digit register `(a_t, c_t, p_t)` of the outside-in column transducer. -/
structure PhaseSlot where
  a : ℕ
  c : ℕ
  pBuf : ℕ
  deriving DecidableEq, Repr

/-- Pure `Bool` equality on `PhaseSlot`. -/
def eqPhaseSlot (x y : PhaseSlot) : Bool :=
  Nat.beq x.a y.a && Nat.beq x.c y.c && Nat.beq x.pBuf y.pBuf

def eqPhaseSlotList : List PhaseSlot → List PhaseSlot → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqPhaseSlot x y && eqPhaseSlotList xs ys
  | _, _ => false

/-- Full state of the outside-in carry transducer: `p` phase slots plus a FIFO shift buffer. -/
structure TransducerState where
  phases : List PhaseSlot
  fifo : List (ℕ × ℕ)
  deriving DecidableEq, Repr

/-- Exact multi-phase column transition across `t = 0, ..., p - 1`. -/
def stepPhasesList (b : ℕ) : List Bool → List PhaseSlot → ℕ → ℕ →
    List ((ℕ × ℕ) × List PhaseSlot)
  | [], [], hi, lo => [((hi, lo), [])]
  | ov_t :: ovs, ph :: phs, hi, lo =>
    let s := hi + lo
    let loOut := (s + ph.a) % b
    let aNext := (s + ph.a) / b
    let stepC (cIn : ℕ) : List ((ℕ × ℕ) × List PhaseSlot) :=
      if (s + cIn) / b == ph.c then
        let hiOut := (s + cIn) % b
        let np := if ov_t then hiOut else 0
        let nextHi := if ov_t then ph.pBuf else hiOut
        (stepPhasesList b ovs phs nextHi loOut).map fun (outPair, restPhs) =>
          (outPair, ⟨aNext, cIn, np⟩ :: restPhs)
      else []
    stepC 0 ++ stepC 1
  | _, _, _, _ => []

/-- Single-column transition of the `OuterAutomaton` (`dBuf = 0`). -/
def outerStep (b : ℕ) (ov : List Bool) (isRoot : Bool) (st : TransducerState)
    (hi0 lo0 : ℕ) : List TransducerState :=
  if (if isRoot then 1 ≤ hi0 else true) && (hi0 < b) && (lo0 < b) then
    (stepPhasesList b ov st.phases hi0 lo0).filterMap fun (outPair, nextPhs) =>
      if outPair.1 == hi0 && outPair.2 == lo0 then
        some ⟨nextPhs, []⟩
      else none
  else []

/-- Single-column transition of the `JunctionAutomaton` (`dBuf ≥ 0`). -/
def junctionStep (b : ℕ) (ov : List Bool) (u0 v0 : ℕ) (isRoot : Bool)
    (st : TransducerState) (hi0 lo0 : ℕ) : List TransducerState :=
  if (hi0 < b) && (lo0 < b) && !(isRoot && (hi0 == u0) && (lo0 == v0)) then
    match st.fifo with
    | [] =>
      (stepPhasesList b ov st.phases hi0 lo0).filterMap fun (outPair, nextPhs) =>
        if outPair.1 == hi0 && outPair.2 == lo0 then
          some ⟨nextPhs, []⟩
        else none
    | oldest :: restFifo =>
      (stepPhasesList b ov st.phases hi0 lo0).filterMap fun (outPair, nextPhs) =>
        if outPair.1 == oldest.1 && outPair.2 == oldest.2 then
          some ⟨nextPhs, restFifo ++ [(hi0, lo0)]⟩
        else none
  else []

/-- Exterior root state `(a_t = 0, c_t = λ_t, p_t = λ_t)` of `OuterAutomaton`. -/
def outerRootState (ov : List Bool) : TransducerState :=
  ⟨ov.map (fun o => ⟨0, if o then 1 else 0, if o then 1 else 0⟩), []⟩

/-- Check whether `st` is an `OUTER_PROP` steady-state carry vector. -/
def isOuterPropHit (b : ℕ) : List Bool → List PhaseSlot → Bool
  | [], [] => true
  | o :: ovs, ph :: phs =>
    (ph.a ≤ 1) && (ph.c == 1 - ph.a) && (!o || (ph.pBuf == (b - 1) * ph.a)) &&
      isOuterPropHit b ovs phs
  | _, _ => false

/-- Build the `OUTER_SYM(d0)` target phase-slot vector if `d0` is `p`-periodic under `symDigitMap b`. -/
def buildSymPhasesAux (b : ℕ) : List Bool → ℕ → Option (ℕ × List PhaseSlot)
  | [], d => some (d, [])
  | o :: ovs, d =>
    if 2 * d == b - 1 then none
    else
      let h := if b ≤ 2 * d then 1 else 0
      let dn := (2 * d + h) % b
      match buildSymPhasesAux b ovs dn with
      | none => none
      | some (dEnd, rest) =>
        some (dEnd, ⟨h, h, if o then dn else 0⟩ :: rest)

def outerSymTarget (b : ℕ) (ov : List Bool) (d0 : ℕ) : Option TransducerState :=
  match buildSymPhasesAux b ov d0 with
  | none => none
  | some (dEnd, phs) => if dEnd == d0 then some ⟨phs, []⟩ else none

def isOuterSymHit (b : ℕ) (ov : List Bool) (st : TransducerState) : Bool :=
  st.fifo.isEmpty &&
  (List.range b).any fun d0 =>
    match outerSymTarget b ov d0 with
    | none => false
    | some tgt => eqPhaseSlotList tgt.phases st.phases

def isOuterAnyHit (b : ℕ) (ov : List Bool) (st : TransducerState) : Bool :=
  isOuterPropHit b ov st.phases || isOuterSymHit b ov st

/-- Root state of `JunctionAutomaton` for outer carry vector `aBits` and shift buffer `dBuf`. -/
def junctionRootState (b : ℕ) (ov aBits : List Bool) (dBuf : ℕ) : TransducerState :=
  let aLast := if aBits.getLastD false then 1 else 0
  let u0 := (b - 1) * aLast
  let v0 := (b - 1) - u0
  let phs := (List.zip ov aBits).map fun (o, abit) =>
    let a := if abit then 1 else 0
    ⟨a, 1 - a, if o then (b - 1) * a else 0⟩
  ⟨phs, List.replicate dBuf (u0, v0)⟩

/-- Single-phase center-slice evolution across `t = 0, ..., p - 1`: evolves an inner digit slice
`cur` (`[]` for even center, `[z0]` for odd center) via `addLSBAux b cur.reverse cur ph.a`,
checking `carryOut == ph.c` and prepending `ph.pBuf` on overflow steps `ov_t = true`. -/
def stepCenterPhases (b : ℕ) : List Bool → List PhaseSlot → List ℕ → Option (List ℕ)
  | [], [], cur => some cur
  | ov_t :: ovs, ph :: phs, cur =>
    let res := addLSBAux b cur.reverse cur ph.a
    if res.2 == ph.c then
      let nxt := if ov_t then ph.pBuf :: res.1.reverse else res.1.reverse
      stepCenterPhases b ovs phs nxt
    else none
  | _, _, _ => none

/-- Check whether transducer state `st` closes an even (`[]`) or odd (`[z0]`, `z0 < b`) finite
center slice against `st.fifo` (`cur_p = fifo.map Prod.fst ++ cur_0 ++ (fifo.map Prod.snd).reverse`). -/
def isCenterHit (b : ℕ) (ov : List Bool) (st : TransducerState) : Bool :=
  let target (s0 : List ℕ) : List ℕ :=
    st.fifo.map Prod.fst ++ s0 ++ (st.fifo.map Prod.snd).reverse
  (stepCenterPhases b ov st.phases [] == some (target [])) ||
  (List.range b).any fun z0 =>
    stepCenterPhases b ov st.phases [z0] == some (target [z0])

/-- Valid `OuterAutomaton` walk of column pairs starting from `st` at root flag `isRoot`. -/
inductive ValidOuterWalk (b : ℕ) (ov : List Bool) :
    Bool → TransducerState → List (ℕ × ℕ) → TransducerState → Prop where
  | nil (isRoot : Bool) (st : TransducerState) :
      ValidOuterWalk b ov isRoot st [] st
  | cons {isRoot : Bool} {st st1 stEnd : TransducerState} {col : ℕ × ℕ} {cols : List (ℕ × ℕ)} :
      st1 ∈ outerStep b ov isRoot st col.1 col.2 →
      ValidOuterWalk b ov false st1 cols stEnd →
      ValidOuterWalk b ov isRoot st (col :: cols) stEnd

/-- Valid `JunctionAutomaton` walk of column pairs starting from `st` at root flag `isRoot`. -/
inductive ValidJunctionWalk (b : ℕ) (ov : List Bool) (u0 v0 : ℕ) :
    Bool → TransducerState → List (ℕ × ℕ) → TransducerState → Prop where
  | nil (isRoot : Bool) (st : TransducerState) :
      ValidJunctionWalk b ov u0 v0 isRoot st [] st
  | cons {isRoot : Bool} {st st1 stEnd : TransducerState} {col : ℕ × ℕ} {cols : List (ℕ × ℕ)} :
      st1 ∈ junctionStep b ov u0 v0 isRoot st col.1 col.2 →
      ValidJunctionWalk b ov u0 v0 false st1 cols stEnd →
      ValidJunctionWalk b ov u0 v0 isRoot st (col :: cols) stEnd

/-- Cyclic left rotation of a list by `rot` positions. -/
def rotateList {α : Type*} (xs : List α) (rot : ℕ) : List α :=
  let r := rot % xs.length
  xs.drop r ++ xs.take r

/-- Recursive generator of `Bool` lists of length `n` with `≤ w` `true` entries. -/
def genBitVecs : ℕ → ℕ → List (List Bool)
  | 0, _ => [[]]
  | n + 1, 0 => (genBitVecs n 0).map (false :: ·)
  | n + 1, w + 1 =>
    (genBitVecs n (w + 1)).map (false :: ·) ++ (genBitVecs n w).map (true :: ·)

/-- Lexicographic `≤` on equal-length `Bool` lists (`false < true`). -/
def boolListLe : List Bool → List Bool → Bool
  | [], [] => true
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | _ :: xs, _ :: ys => boolListLe xs ys
  | _, _ => false

/-- Check whether `ov` (ending in `true`) is lexicographically `≤` all cyclic rotations ending in `true`. -/
def isCanonEndTrue (ov : List Bool) : Bool :=
  (List.range ov.length).all fun r =>
    let rot := rotateList ov r
    if rot.getLastD false then boolListLe ov rot else true

/-- Canonical end-`true` necklaces of period `p ≥ 2` with `2 * Λ ≤ p` (`Λ ≥ 1`). -/
def canonEndTrueNecklaces (p : ℕ) : List (List Bool) :=
  if p < 2 then []
  else
    let prefixes := genBitVecs (p - 1) (p / 2 - 1)
    (prefixes.map (· ++ [true])).filter isCanonEndTrue

/-- Check whether a Boolean list is an alternating `[false, true]^r` pattern. -/
def isAlt01BoolList : List Bool → Bool
  | [] => true
  | [true] => false
  | [false] => false
  | false :: true :: rest => isAlt01BoolList rest
  | _ => false

/-- Canonical end-`true` `p = 11, Λ = 4` Base-10 necklace and its outer `PROP` carry vector. -/
def base10P11Ov : List Bool :=
  [false, false, false, false, true, true, true, false, false, false, true]

def base10P11ABits : List Bool :=
  rotateList [true, false, true, false, false, true, true, false, false, true, true] 7

/-- Canonical end-`true` `p = 12, Λ = 3` Base-10 necklace and its three outer `PROP` carry vectors. -/
def base10P12Ov : List Bool :=
  [false, false, false, true, false, false, false, true, false, false, false, true]

def base10P12ABits_5a9 : List Bool :=
  rotateList [true, false, false, true, false, true, false, true, true, false, true, false] 9

def base10P12ABits_95a : List Bool :=
  rotateList [false, true, false, true, true, false, true, false, true, false, false, true] 9

def base10P12ABits_a95 : List Bool :=
  rotateList [true, false, true, false, true, false, false, true, false, true, false, true] 9

/-- Concrete Base-4 1-run template `(21330102132 1^{m+5} 3213003312)_4` from Seal (1996). Lean
proves validity and closure for some `m0`, not palindrome avoidance. -/
def seal1996Base4Template (m0 : ℕ) : KRunTemplate where
  b := 4
  k := 1
  m0 := m0
  blocks := fun i => match i.1 with
    | 0 => [2, 1, 3, 3, 0, 1, 0, 2, 1, 3, 2]
    | _ => [3, 2, 1, 3, 0, 0, 3, 3, 1, 2]
  runDigit := fun _ => 1
  slope := fun _ => 1
  offset := fun _ => 5

/-- Concrete Base-2 2-run template `(10 1^m 01 0^m)_2` for `m ≥ m0`. Some threshold `m0` makes it
a Lychrel template (`duncan_base2_tworun_lychrel`). The thresholds 0 and 1 do not, because at
`m = 1` one step takes `101010` to the palindrome `111111`. -/
def duncanBase2Template (m0 : ℕ) : KRunTemplate where
  b := 2
  k := 2
  m0 := m0
  blocks := fun i => match i.1 with
    | 0 => [1, 0]
    | 1 => [0, 1]
    | _ => []
  runDigit := fun j => match j.1 with
    | 0 => 1
    | _ => 0
  slope := fun _ => 1
  offset := fun _ => 0

/-- Concrete Base-2 2-growing-run zero-drift inner-shield template
`(10 1^{m+1} 01000010111101 0^{m+2})_2`. -/
def as4Base2FourRunTemplate (m0 : ℕ) : KRunTemplate where
  b := 2
  k := 2
  m0 := m0
  blocks := fun i => match i.1 with
    | 0 => [1, 0]
    | 1 => [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1]
    | _ => []
  runDigit := fun j => match j.1 with
    | 0 => 1
    | _ => 0
  slope := fun _ => 1
  offset := fun j => match j.1 with
    | 0 => 1
    | _ => 2

/-- Hypothesis bundle for the conditional `1 ≤ p ≤ 15` exclusion
(`base10_no_krun_template_le_15_nogo`). The four fields are atomic finite-automaton
reachability predicates over `p ∈ {8, 11, 12, 14, 15}`. Lean does not prove them here. The
companion archive holds two C programs that search these automata outside Lean.
`verify_predicates.c` is written from the Lean definitions and decides the four fields as they
are stated below. For the first three it searches all reachable states for each of the 2,138
representatives in `canonEndTrueNecklaces p` at these periods (1 to 244,785 states each), and
for the fourth all states reachable from its one root (23,924 states). At periods 11 and 12 it
compares the terminal phases of every hit with those named below. It finds that all four hold,
and `verify_predicates.json` is its record.
`carry_transducer.c` takes as representative the smallest integer mask over rotations. Its
census receipts hold, for each period, the state maximum, the hit totals and the last overflow
mask with a PROP hit, so that census does not by itself settle the four fields. Three
receipts (M1, blind and supplemental) record its searches and report equal counts for a further
program whose source is not archived.
A Python checker compares hashes and selected results without running C. For the M1 and blind
receipts it accepts the original and the reader copy, from which metadata was removed.
No search is a Lean proof, and all four fields remain hypotheses. -/
structure HighStateAutomatonCerts10Spec : Prop where
  outer_p8_p14_p15_empty :
    ∀ p ∈ ({8, 14, 15} : Finset ℕ), ∀ ov ∈ canonEndTrueNecklaces p,
      ∀ cols stEnd, cols ≠ [] →
        ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd →
        isOuterAnyHit 10 ov stEnd = false
  outer_p11_unique :
    ∀ ov ∈ canonEndTrueNecklaces 11,
      ∀ cols stEnd, cols ≠ [] →
        ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd →
        isOuterAnyHit 10 ov stEnd = true →
        ov = base10P11Ov ∧
        stEnd.phases = (junctionRootState 10 base10P11Ov base10P11ABits 0).phases
  outer_p12_unique :
    ∀ ov ∈ canonEndTrueNecklaces 12,
      ∀ cols stEnd, cols ≠ [] →
        ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd →
        isOuterAnyHit 10 ov stEnd = true →
        ov = base10P12Ov ∧
        ∃ aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool)),
          stEnd.phases = (junctionRootState 10 base10P12Ov aBits 0).phases
  p11_center_empty :
    ∀ cols stEnd,
      ValidJunctionWalk 10 base10P11Ov 9 0 true
        (junctionRootState 10 base10P11Ov base10P11ABits 2) cols stEnd →
      isCenterHit 10 base10P11Ov stEnd = false

end LychrelBase10NoGo
