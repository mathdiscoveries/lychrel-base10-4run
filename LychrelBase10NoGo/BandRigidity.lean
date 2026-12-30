/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo.Defs
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Unfolded `k`-Run Periodic Templates & Theorem 1: Even-Base Band Rigidity

Formalizes general base-`b` (`b ≥ 2`) reverse-and-add arithmetic on `ℕ` and on canonical
MSB-first digit words, the 1-digit steady-state carry stabilization law, unfolded `k`-run (`k ≥ 1`)
periodic reverse-and-add templates `W_0(m)` with arbitrary finite boundary/junction/center blocks
`A_0, ..., A_k` of arbitrary widths and arbitrary positive integer slope vectors
`(c_1, ..., c_k) ∈ ℕ_{≥ 1}^k`, Lemma 2.1 (Global Growth Identity), **Theorem 1**
(`even_base_band_rigidity` and `palindromic_slope_band_rigidity` for all even `b ≥ 2` and all
`p ≥ 1`), the Base-10 symmetric orbit partition, 2-run SCC classification on `{0..9}^2`
(5 recurrent SCCs and 88 transient singleton SCCs), and disjoint cyclic inventory check of the
33 4-run components (144 states from Shadow `as4`), and the universal all-period `(0, 0)` / `(b - 1, b - 1)` outer
no-go theorem (`outer_zero_zero_impossible`, `outer_max_max_impossible`).
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. Base-`b` Reverse-and-Add Dynamics on `ℕ` and Canonical Digit Words -/

/-- Every base-`b` Lychrel number under `t ≥ 0` also avoids palindromes for all `t ≥ 1`. -/
theorem IsLychrelNat.no_pal_pos {b n : ℕ} (h : IsLychrelNat b n) :
    ∀ t : ℕ, 1 ≤ t → ¬ IsPalindromeNat b ((revAddStep b)^[t] n) :=
  fun t _ => h t

/-- Canonical validity of a least-significant-digit-first base-`b` digit list. -/
def ValidLSB (b : ℕ) (l : List ℕ) : Prop :=
  (∀ d ∈ l, d < b) ∧ (∀ h : l ≠ [], l.getLast h ≠ 0)

instance decidableValidMSB (b : ℕ) (ds : List ℕ) : Decidable (ValidMSB b ds) := by
  unfold ValidMSB
  infer_instance

/-- Reversing a valid MSB-first base-`b` word yields a valid LSB-first base-`b` list. -/
theorem ValidMSB.validLSB_reverse {b : ℕ} {ds : List ℕ} (h : ValidMSB b ds) :
    ValidLSB b ds.reverse := by
  rcases h with ⟨hne, hlt, hhead⟩
  refine ⟨?_, ?_⟩
  · intro d hd
    exact hlt d (List.mem_reverse.mp hd)
  · intro _
    cases ds with
    | nil => exact (hne rfl).elim
    | cons a tl =>
      simp only [List.reverse_cons, List.getLast_append_singleton]
      intro ha
      apply hhead
      simp [ha]

/-- `Nat.digits b` is the left inverse of `Nat.ofDigits b` on valid LSB-first lists (`2 ≤ b`). -/
theorem digits_ofDigits_validLSB {b : ℕ} (hb : 2 ≤ b) {l : List ℕ} (hl : ValidLSB b l) :
    Nat.digits b (Nat.ofDigits b l) = l :=
  Nat.digits_ofDigits b (by omega) l hl.1 hl.2

/-- `Nat.digits b` recovers `ds.reverse` from `ofDigitsMSB b ds` for any valid MSB-first word. -/
theorem digits_ofDigitsMSB {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    Nat.digits b (ofDigitsMSB b ds) = ds.reverse :=
  digits_ofDigits_validLSB hb hds.validLSB_reverse

/-- On a valid MSB-first word `ds`, `revNat b (ofDigitsMSB b ds) = Nat.ofDigits b ds`. -/
theorem revNat_ofDigitsMSB {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    revNat b (ofDigitsMSB b ds) = Nat.ofDigits b ds := by
  unfold revNat
  rw [digits_ofDigitsMSB hb hds, List.reverse_reverse]

/-- A valid MSB-first word represents a base-`b` palindrome iff it equals its reversal. -/
theorem isPalindromeNat_ofDigitsMSB {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    IsPalindromeNat b (ofDigitsMSB b ds) ↔ ds.reverse = ds := by
  unfold IsPalindromeNat
  rw [digits_ofDigitsMSB hb hds, List.reverse_reverse]
  exact eq_comm

/-- `ofDigitsMSB b` is injective on valid MSB-first base-`b` words (`2 ≤ b`). -/
theorem ofDigitsMSB_inj {b : ℕ} (hb : 2 ≤ b) {ds₁ ds₂ : List ℕ}
    (h₁ : ValidMSB b ds₁) (h₂ : ValidMSB b ds₂)
    (heq : ofDigitsMSB b ds₁ = ofDigitsMSB b ds₂) : ds₁ = ds₂ := by
  have hd : Nat.digits b (ofDigitsMSB b ds₁) = Nat.digits b (ofDigitsMSB b ds₂) :=
    congrArg (Nat.digits b) heq
  rw [digits_ofDigitsMSB hb h₁, digits_ofDigitsMSB hb h₂] at hd
  exact List.reverse_injective hd

/-- Value of `Nat.ofDigits b` on a list concatenation `l₁ ++ l₂`. -/
theorem ofDigits_append (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ']
    ring

/-- Upper bound: any LSB-first list `l` with digits `< b` satisfies
`Nat.ofDigits b l < b ^ l.length`. -/
theorem ofDigits_lt_pow_length {b : ℕ} {l : List ℕ} (hlt : ∀ d ∈ l, d < b) :
    Nat.ofDigits b l < b ^ l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : a + 1 ≤ b := hlt a (List.mem_cons_self ..)
    have htl : Nat.ofDigits b tl + 1 ≤ b ^ tl.length :=
      ih (fun d hd => hlt d (List.mem_cons_of_mem a hd))
    simp only [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc
      a + b * Nat.ofDigits b tl < b + b * Nat.ofDigits b tl := by omega
      _ = b * (Nat.ofDigits b tl + 1) := by ring
      _ ≤ b * b ^ tl.length := Nat.mul_le_mul_left b htl

/-- Lower bound: any valid MSB-first base-`b` word `ds` satisfies
`b ^ (ds.length - 1) ≤ ofDigitsMSB b ds`. -/
theorem pow_length_sub_one_le_ofDigitsMSB {b : ℕ} {ds : List ℕ} (hds : ValidMSB b ds) :
    b ^ (ds.length - 1) ≤ ofDigitsMSB b ds := by
  rcases hds with ⟨hne, _, hhead⟩
  cases ds with
  | nil => exact (hne rfl).elim
  | cons a tl =>
    have ha : 1 ≤ a := by
      have ha0 : a ≠ 0 := fun h => hhead (by simp [h])
      omega
    unfold ofDigitsMSB
    rw [List.reverse_cons, ofDigits_append]
    simp only [List.length_cons, Nat.add_sub_cancel, List.length_reverse,
      Nat.ofDigits_singleton]
    have hmul : b ^ tl.length * 1 ≤ b ^ tl.length * a := Nat.mul_le_mul_left _ ha
    omega

/-- Arithmetic soundness of `addLSBAux`. -/
theorem ofDigits_addLSBAux (b : ℕ) :
    ∀ (as ds : List ℕ) (c : ℕ), as.length = ds.length →
      Nat.ofDigits b (addLSBAux b as ds c).1 + (addLSBAux b as ds c).2 * b ^ as.length =
        Nat.ofDigits b as + Nat.ofDigits b ds + c
  | [], [], c, _ => by simp [addLSBAux]
  | a :: as, d :: ds, c, hlen => by
    have hlen' : as.length = ds.length := by simpa using hlen
    have ih := ofDigits_addLSBAux b as ds ((a + d + c) / b) hlen'
    have hdiv : (a + d + c) % b + b * ((a + d + c) / b) = a + d + c :=
      Nat.mod_add_div (a + d + c) b
    simp only [addLSBAux, Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc
      (a + d + c) % b + b * Nat.ofDigits b (addLSBAux b as ds ((a + d + c) / b)).1 +
          (addLSBAux b as ds ((a + d + c) / b)).2 * (b * b ^ as.length)
        = (a + d + c) % b + b * (Nat.ofDigits b (addLSBAux b as ds ((a + d + c) / b)).1 +
            (addLSBAux b as ds ((a + d + c) / b)).2 * b ^ as.length) := by ring
      _ = (a + d + c) % b + b * (Nat.ofDigits b as + Nat.ofDigits b ds + (a + d + c) / b) := by
            rw [ih]
      _ = ((a + d + c) % b + b * ((a + d + c) / b)) + b * Nat.ofDigits b as +
            b * Nat.ofDigits b ds := by ring
      _ = a + d + c + b * Nat.ofDigits b as + b * Nat.ofDigits b ds := by rw [hdiv]
      _ = a + b * Nat.ofDigits b as + (d + b * Nat.ofDigits b ds) + c := by ring
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

/-- `addLSBAux` preserves list length on equal-length inputs. -/
theorem addLSBAux_length (b : ℕ) :
    ∀ (as ds : List ℕ) (c : ℕ), as.length = ds.length →
      (addLSBAux b as ds c).1.length = as.length
  | [], [], _, _ => by simp [addLSBAux]
  | a :: as, d :: ds, c, hlen => by
    have hlen' : as.length = ds.length := by simpa using hlen
    simp [addLSBAux, addLSBAux_length b as ds ((a + d + c) / b) hlen']
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen

/-- Every digit produced by `addLSBAux b` (`0 < b`) is strictly less than `b`. -/
theorem addLSBAux_digits_lt {b : ℕ} (hb : 0 < b) :
    ∀ (as ds : List ℕ) (c : ℕ) (x : ℕ), x ∈ (addLSBAux b as ds c).1 → x < b
  | [], [], _, _, hx => by simp [addLSBAux] at hx
  | a :: as, d :: ds, c, x, hx => by
    simp only [addLSBAux, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Nat.mod_lt _ hb
    · exact addLSBAux_digits_lt hb as ds ((a + d + c) / b) x hx'
  | [], _ :: _, _, _, hx => by simp [addLSBAux] at hx
  | _ :: _, [], _, _, hx => by simp [addLSBAux] at hx

/-- Carry-out of `addLSBAux b` (`0 < b`) stays `≤ 1` whenever input digits are `< b` and `c ≤ 1`. -/
theorem addLSBAux_carry_le {b : ℕ} (hb : 0 < b) :
    ∀ (as ds : List ℕ) (c : ℕ), as.length = ds.length →
      (∀ x ∈ as, x < b) → (∀ x ∈ ds, x < b) → c ≤ 1 →
      (addLSBAux b as ds c).2 ≤ 1
  | [], [], c, _, _, _, hc => by simpa [addLSBAux] using hc
  | a :: as, d :: ds, c, hlen, has, hds, hc => by
    have hlen' : as.length = ds.length := by simpa using hlen
    have ha : a < b := has a (List.mem_cons_self ..)
    have hd : d < b := hds d (List.mem_cons_self ..)
    have hlt2 : (a + d + c) / b < 2 := by
      apply Nat.div_lt_of_lt_mul
      omega
    exact addLSBAux_carry_le hb as ds ((a + d + c) / b) hlen'
      (fun x hx => has x (List.mem_cons_of_mem a hx))
      (fun x hx => hds x (List.mem_cons_of_mem d hx)) (by omega)
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _, _ => by simp at hlen

/-- Block composition law for `addLSBAux b` on concatenated equal-length LSB segments. -/
theorem addLSBAux_append (b : ℕ) :
    ∀ (as₁ ds₁ as₂ ds₂ : List ℕ) (c : ℕ),
      as₁.length = ds₁.length →
      addLSBAux b (as₁ ++ as₂) (ds₁ ++ ds₂) c =
        let r₁ := addLSBAux b as₁ ds₁ c
        let r₂ := addLSBAux b as₂ ds₂ r₁.2
        (r₁.1 ++ r₂.1, r₂.2)
  | [], [], as₂, ds₂, c, _ => by simp [addLSBAux]
  | a :: as₁, d :: ds₁, as₂, ds₂, c, hlen => by
    have hlen' : as₁.length = ds₁.length := by simpa using hlen
    have ih := addLSBAux_append b as₁ ds₁ as₂ ds₂ ((a + d + c) / b) hlen'
    simp only [List.cons_append, addLSBAux, ih]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

/-- `stepOverflow b ds ≤ 1` for every digit list `ds` with digits `< b` (`2 ≤ b`). -/
theorem stepOverflow_le_one {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ∀ d ∈ ds, d < b) :
    stepOverflow b ds ≤ 1 :=
  addLSBAux_carry_le (by omega) ds.reverse ds 0 (by simp)
    (fun d hd => hds d (List.mem_reverse.mp hd)) hds (by omega)

/-- Exact length evolution of `revAddWord b ds`: increases by `stepOverflow b ds ∈ {0, 1}`. -/
theorem revAddWord_length {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ∀ d ∈ ds, d < b) :
    (revAddWord b ds).length = ds.length + stepOverflow b ds := by
  have hov : stepOverflow b ds ≤ 1 := stepOverflow_le_one hb hds
  have hlen : (addLSBAux b ds.reverse ds 0).1.length = ds.length := by
    rw [addLSBAux_length b ds.reverse ds 0 (by simp), List.length_reverse]
  unfold revAddWord stepOverflow at hov ⊢
  rcases hres : addLSBAux b ds.reverse ds 0 with ⟨sumLSB, carry⟩
  rw [hres] at hov hlen
  cases carry with
  | zero => simp [finishMSB, hlen]
  | succ c =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp [finishMSB, hlen]

/-- `ofDigitsMSB b (revAddWord b ds) = revAddStep b (ofDigitsMSB b ds)` for any valid MSB word. -/
theorem ofDigitsMSB_revAddWord {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    ofDigitsMSB b (revAddWord b ds) = revAddStep b (ofDigitsMSB b ds) := by
  have hlen : ds.reverse.length = ds.length := List.length_reverse
  have hval := ofDigits_addLSBAux b ds.reverse ds 0 hlen
  have hreslen : (addLSBAux b ds.reverse ds 0).1.length = ds.length := by
    rw [addLSBAux_length b ds.reverse ds 0 hlen, List.length_reverse]
  unfold revAddWord revAddStep
  rw [revNat_ofDigitsMSB hb hds]
  unfold ofDigitsMSB at hval ⊢
  rcases hres : addLSBAux b ds.reverse ds 0 with ⟨sumLSB, carry⟩
  rw [hres] at hval hreslen
  cases carry with
  | zero =>
    simp only [finishMSB, List.reverse_reverse]
    simp only [zero_mul, add_zero] at hval
    exact hval
  | succ c =>
    simp only [finishMSB]
    rw [List.reverse_cons, ofDigits_append, List.reverse_reverse, hreslen,
      Nat.ofDigits_singleton]
    rw [List.length_reverse, add_zero] at hval
    linarith

/-- `revAddWord b` preserves `ValidMSB b` for every base `b ≥ 2`. -/
theorem revAddWord_valid {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    ValidMSB b (revAddWord b ds) := by
  have hlen : ds.reverse.length = ds.length := List.length_reverse
  have hreslen : (addLSBAux b ds.reverse ds 0).1.length = ds.length := by
    rw [addLSBAux_length b ds.reverse ds 0 hlen, List.length_reverse]
  have hcarry : (addLSBAux b ds.reverse ds 0).2 ≤ 1 :=
    stepOverflow_le_one hb hds.2.1
  have hdigits : ∀ d ∈ (addLSBAux b ds.reverse ds 0).1, d < b :=
    addLSBAux_digits_lt (by omega) ds.reverse ds 0
  have hval : ofDigitsMSB b (revAddWord b ds) = revAddStep b (ofDigitsMSB b ds) :=
    ofDigitsMSB_revAddWord hb hds
  unfold revAddWord at hval ⊢
  rcases hres : addLSBAux b ds.reverse ds 0 with ⟨sumLSB, carry⟩
  rw [hres] at hreslen hcarry hdigits hval
  cases carry with
  | zero =>
    simp only [finishMSB] at hval ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro hempty
      have h0 : sumLSB.length = 0 := by simpa using congrArg List.length hempty
      rw [hreslen] at h0
      exact hds.1 (List.eq_nil_of_length_eq_zero h0)
    · intro d hd
      exact hdigits d (List.mem_reverse.mp hd)
    · intro hhead
      cases hrev : sumLSB.reverse with
      | nil => simp [hrev] at hhead
      | cons a tl =>
        rw [hrev] at hhead hval
        have ha0 : a = 0 := by simpa using hhead
        subst ha0
        have htl_len : tl.length = ds.length - 1 := by
          have h1 : (0 :: tl).length = ds.length := by
            rw [← hrev, List.length_reverse, hreslen]
          simp at h1
          omega
        have hupper : ofDigitsMSB b (0 :: tl) < b ^ (ds.length - 1) := by
          unfold ofDigitsMSB
          rw [List.reverse_cons, ofDigits_append]
          simp only [Nat.ofDigits_singleton, mul_zero, add_zero]
          have hlt_tl : ∀ d ∈ tl.reverse, d < b := by
            intro d hd
            have hd' : d ∈ (0 :: tl) := List.mem_cons_of_mem 0 (List.mem_reverse.mp hd)
            rw [← hrev] at hd'
            exact hdigits d (List.mem_reverse.mp hd')
          have hlt := ofDigits_lt_pow_length hlt_tl
          rwa [List.length_reverse, htl_len] at hlt
        have hlower : b ^ (ds.length - 1) ≤ ofDigitsMSB b ds :=
          pow_length_sub_one_le_ofDigitsMSB hds
        unfold revAddStep at hval
        omega
  | succ c =>
    have hc0 : c = 0 := by omega
    subst hc0
    simp only [finishMSB]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · omega
      · exact hdigits d (List.mem_reverse.mp hd')
    · simp

/-- Iterated `revAddWord b` preserves `ValidMSB b`. -/
theorem revAddWord_iterate_valid {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    ∀ t : ℕ, ValidMSB b ((revAddWord b)^[t] ds)
  | 0 => hds
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact revAddWord_valid hb (revAddWord_iterate_valid hb hds t)

/-- Iterated `revAddStep b` on `ofDigitsMSB b ds` equals `ofDigitsMSB b` of iterated `revAddWord b`. -/
theorem revAddStep_iterate_ofDigitsMSB {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    ∀ t : ℕ, (revAddStep b)^[t] (ofDigitsMSB b ds) = ofDigitsMSB b ((revAddWord b)^[t] ds)
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      revAddStep_iterate_ofDigitsMSB hb hds t,
      ← ofDigitsMSB_revAddWord hb (revAddWord_iterate_valid hb hds t)]

/-- Exact `p`-step digit-length growth formula on valid MSB words. -/
theorem revAddWord_iterate_length {b : ℕ} (hb : 2 ≤ b) {ds : List ℕ} (hds : ValidMSB b ds) :
    ∀ p : ℕ, ((revAddWord b)^[p] ds).length =
      ds.length + ∑ t ∈ Finset.range p, stepOverflow b ((revAddWord b)^[t] ds)
  | 0 => by simp
  | p + 1 => by
    rw [Function.iterate_succ_apply',
      revAddWord_length hb (revAddWord_iterate_valid hb hds p).2.1,
      revAddWord_iterate_length hb hds p, Finset.sum_range_succ, Nat.add_assoc]

/-! ## 2. 1-Digit Steady-State Carry Stabilization Law (`Lemma 1`) -/

/-- Paired-run carry class (`ABSORB` when `S < b - 1`, `PROP` when `S = b - 1`, `GEN` when `S ≥ b`). -/
inductive PairClass where
  | absorb
  | prop
  | gen
  deriving DecidableEq, Repr

/-- Classify a paired column `(dLo, dHi)` in base `b`. -/
def classifyPair (b dLo dHi : ℕ) : PairClass :=
  if dLo + dHi < b - 1 then .absorb
  else if dLo + dHi = b - 1 then .prop
  else .gen

theorem symDigitMap_lt {b d : ℕ} (hb : 0 < b) : symDigitMap b d < b :=
  Nat.mod_lt _ hb

/-- Steady-state interior digit written by a paired run `(dLo, dHi)` with incoming carry `cIn`. -/
def steadyPairDigit (b dLo dHi cIn : ℕ) : ℕ :=
  if dLo + dHi = b - 1 then (b - 1) * (1 - cIn)
  else (dLo + dHi + if b ≤ dLo + dHi then 1 else 0) % b

theorem steadyPairDigit_comm (b dLo dHi cIn : ℕ) :
    steadyPairDigit b dLo dHi cIn = steadyPairDigit b dHi dLo cIn := by
  unfold steadyPairDigit
  rw [Nat.add_comm]

theorem steadyPairDigit_lt {b dLo dHi cIn : ℕ} (hb : 2 ≤ b) :
    steadyPairDigit b dLo dHi cIn < b := by
  unfold steadyPairDigit
  by_cases h : dLo + dHi = b - 1
  · simp only [h, ↓reduceIte]
    have hle : (b - 1) * (1 - cIn) ≤ (b - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [h, ↓reduceIte]
    exact Nat.mod_lt _ (by omega)

/-- `symDigitMap b d` agrees with `steadyPairDigit b d d cIn` whenever `2 * d ≠ b - 1`. -/
theorem steadyPairDigit_self_eq_symDigitMap {b d cIn : ℕ} (h : 2 * d ≠ b - 1) :
    steadyPairDigit b d d cIn = symDigitMap b d := by
  unfold steadyPairDigit symDigitMap
  have h2 : d + d = 2 * d := by omega
  rw [h2]
  simp only [h, ↓reduceIte]

/-- Single-column `PROP` law: when `dLo + dHi = b - 1` (`2 ≤ b`) and `c ≤ 1`,
`(dLo + dHi + c) % b = (b - 1) * (1 - c)` and `(dLo + dHi + c) / b = c`. -/
theorem prop_column_div_mod {b dLo dHi c : ℕ} (hb : 2 ≤ b)
    (hsum : dLo + dHi = b - 1) (hc : c ≤ 1) :
    (dLo + dHi + c) % b = (b - 1) * (1 - c) ∧ (dLo + dHi + c) / b = c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · have hlt : dLo + dHi + 0 < b := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    omega
  · have heq : dLo + dHi + 1 = b := by omega
    rw [heq, Nat.mod_self, Nat.div_self (by omega)]
    simp

/-- **Lemma 1a (`PROP` steady-state conveyor, 0 transient digits)**: when `dLo + dHi = b - 1`
and `c ≤ 1`, all `L` columns output `(b - 1) * (1 - c)` and preserve carry `c`. -/
theorem addLSBAux_replicate_prop {b dLo dHi c : ℕ} (hb : 2 ≤ b)
    (hsum : dLo + dHi = b - 1) (hc : c ≤ 1) :
    ∀ L : ℕ, addLSBAux b (List.replicate L dLo) (List.replicate L dHi) c =
      (List.replicate L ((b - 1) * (1 - c)), c)
  | 0 => rfl
  | L + 1 => by
    have hcol := prop_column_div_mod hb hsum hc
    simp only [List.replicate_succ, addLSBAux, hcol.1, hcol.2]
    rw [addLSBAux_replicate_prop hb hsum hc L]

/-- **Lemma 1b (`ABSORB` steady-state firewall, 1-digit LSB transient)**: when `dLo + dHi < b - 1`,
`c ≤ 1`, and `1 ≤ L`, column 0 outputs `dLo + dHi + c`, the remaining `L - 1` columns output
`dLo + dHi`, and carry resets to `0`. -/
theorem addLSBAux_replicate_absorb {b dLo dHi c : ℕ} (hb : 2 ≤ b)
    (hsum : dLo + dHi < b - 1) (hc : c ≤ 1) :
    ∀ {L : ℕ}, 1 ≤ L →
      addLSBAux b (List.replicate L dLo) (List.replicate L dHi) c =
        ((dLo + dHi + c) :: List.replicate (L - 1) (dLo + dHi), 0) := by
  have hzero : ∀ m : ℕ, addLSBAux b (List.replicate m dLo) (List.replicate m dHi) 0 =
      (List.replicate m (dLo + dHi), 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hlt0 : dLo + dHi < b := by omega
      simp only [List.replicate_succ, addLSBAux, Nat.add_zero,
        Nat.mod_eq_of_lt hlt0, Nat.div_eq_of_lt hlt0]
      rw [ih]
  intro L hL
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hlt : dLo + dHi + c < b := by omega
  simp only [List.replicate_succ, addLSBAux, Nat.mod_eq_of_lt hlt,
    Nat.div_eq_of_lt hlt, Nat.add_sub_cancel]
  rw [hzero m]

/-- **Lemma 1c (`GEN` steady-state source, 1-digit LSB transient)**: when `b ≤ dLo + dHi`,
`dLo < b`, `dHi < b`, `c ≤ 1`, and `1 ≤ L`, column 0 outputs `dLo + dHi + c - b`, the remaining
`L - 1` columns output `dLo + dHi + 1 - b`, and carry resets to `1`. -/
theorem addLSBAux_replicate_gen {b dLo dHi c : ℕ} (hb : 2 ≤ b)
    (hdLo : dLo < b) (hdHi : dHi < b) (hsum : b ≤ dLo + dHi) (hc : c ≤ 1) :
    ∀ {L : ℕ}, 1 ≤ L →
      addLSBAux b (List.replicate L dLo) (List.replicate L dHi) c =
        ((dLo + dHi + c - b) :: List.replicate (L - 1) (dLo + dHi + 1 - b), 1) := by
  have hcol_gen : ∀ k : ℕ, k ≤ 1 →
      (dLo + dHi + k) % b = dLo + dHi + k - b ∧ (dLo + dHi + k) / b = 1 := by
    intro k hk
    have hsplit : dLo + dHi + k = (dLo + dHi + k - b) + b := by omega
    have hrem : dLo + dHi + k - b < b := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hrem,
      Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hrem]
    simp
  have hone : ∀ m : ℕ, addLSBAux b (List.replicate m dLo) (List.replicate m dHi) 1 =
      (List.replicate m (dLo + dHi + 1 - b), 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hc1 := hcol_gen 1 (le_refl 1)
      simp only [List.replicate_succ, addLSBAux, hc1.1, hc1.2]
      rw [ih]
  intro L hL
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have hc0 := hcol_gen c hc
  simp only [List.replicate_succ, addLSBAux, hc0.1, hc0.2, Nat.add_sub_cancel]
  rw [hone m]

/-! ## 3. Piecewise-Affine Symbolic Digit Words (`SymWord`), `slopeProfile`, & Co-Refinement -/

/-- Strict well-formedness of a segment in base `b`: valid digit `< b`, and strictly positive
length (`0 < slope` or `1 ≤ const`) for all large `m`. -/
def Seg.WellFormed (b : ℕ) (s : Seg) : Prop :=
  s.digit < b ∧ (0 < s.slope ∨ 1 ≤ s.const)

/-- Semi-well-formedness allowing zero-length `(slope = 0, const = 0)` segments prior to
coalescing. -/
def Seg.SemiWF (b : ℕ) (s : Seg) : Prop :=
  s.digit < b ∧ (0 < s.slope ∨ 0 ≤ s.const)

theorem Seg.WellFormed.semiWF {b : ℕ} {s : Seg} (h : s.WellFormed b) : s.SemiWF b :=
  ⟨h.1, h.2.imp id (by omega)⟩

/-- Explicit parameter threshold above which a well-formed segment has length `≥ 1` (and `≥ 2`
whenever `0 < s.slope`). -/
def Seg.thresh (s : Seg) : ℕ :=
  (max 0 (2 - s.const)).toNat

theorem Seg.WellFormed.lenInt_ge_of_thresh {b : ℕ} {s : Seg} (hs : s.WellFormed b) {m : ℕ}
    (hm : s.thresh ≤ m) :
    1 ≤ s.lenInt m ∧ (0 < s.slope → 2 ≤ s.lenInt m) := by
  unfold Seg.thresh at hm
  unfold Seg.lenInt
  have hm_int : 2 - s.const ≤ (m : ℤ) := by omega
  have hnn : (0 : ℤ) ≤ (s.slope : ℤ) * (m : ℤ) := by positivity
  rcases hs.2 with hpos | hconst
  · have hsl : (1 : ℤ) ≤ (s.slope : ℤ) := by omega
    have hmul : (1 : ℤ) * (m : ℤ) ≤ (s.slope : ℤ) * (m : ℤ) :=
      Int.mul_le_mul_of_nonneg_right hsl (by omega)
    exact ⟨by omega, fun _ => by omega⟩
  · refine ⟨by omega, fun h => ?_⟩
    have hsl : (1 : ℤ) ≤ (s.slope : ℤ) := by omega
    have hmul : (1 : ℤ) * (m : ℤ) ≤ (s.slope : ℤ) * (m : ℤ) :=
      Int.mul_le_mul_of_nonneg_right hsl (by omega)
    omega

theorem Seg.SemiWF.lenInt_nonneg_of_semiWF {b : ℕ} {s : Seg} (hs : s.SemiWF b) {m : ℕ}
    (hm : s.thresh ≤ m) : 0 ≤ s.lenInt m := by
  unfold Seg.thresh at hm
  unfold Seg.lenInt
  have hm_int : 2 - s.const ≤ (m : ℤ) := by omega
  have hnn : (0 : ℤ) ≤ (s.slope : ℤ) * (m : ℤ) := by positivity
  rcases hs.2 with hpos | hconst
  · have hsl : (1 : ℤ) ≤ (s.slope : ℤ) := by omega
    have hmul : (1 : ℤ) * (m : ℤ) ≤ (s.slope : ℤ) * (m : ℤ) :=
      Int.mul_le_mul_of_nonneg_right hsl (by omega)
    omega
  · omega

theorem evalSegs_append (xs ys : List Seg) (m : ℕ) :
    evalSegs (xs ++ ys) m = evalSegs xs m ++ evalSegs ys m := by
  induction xs with
  | nil => rfl
  | cons s ss ih => simp [evalSegs, ih, List.append_assoc]

theorem evalSegs_reverse (W : List Seg) (m : ℕ) :
    (evalSegs W m).reverse = evalSegs W.reverse m := by
  induction W with
  | nil => rfl
  | cons s ss ih =>
    simp [evalSegs, List.reverse_append, ih, evalSegs_append, Seg.eval, List.reverse_replicate]

/-- Total growth slope of a segment list. -/
def totalSlope : List Seg → ℕ
  | [] => 0
  | s :: ss => s.slope + totalSlope ss

/-- Total constant offset of a segment list. -/
def totalConst : List Seg → ℤ
  | [] => 0
  | s :: ss => s.const + totalConst ss

/-- Maximum `Seg.thresh` across a segment list. -/
def wordThresh : List Seg → ℕ
  | [] => 0
  | s :: ss => max s.thresh (wordThresh ss)

theorem totalSlope_append (xs ys : List Seg) :
    totalSlope (xs ++ ys) = totalSlope xs + totalSlope ys := by
  induction xs with
  | nil => simp [totalSlope]
  | cons s ss ih => simp [totalSlope, ih, Nat.add_assoc]

theorem totalConst_append (xs ys : List Seg) :
    totalConst (xs ++ ys) = totalConst xs + totalConst ys := by
  induction xs with
  | nil => simp [totalConst]
  | cons s ss ih => simp [totalConst, ih, add_assoc]

theorem totalSlope_reverse (W : List Seg) : totalSlope W.reverse = totalSlope W := by
  induction W with
  | nil => rfl
  | cons s ss ih => simp [totalSlope, totalSlope_append, ih, Nat.add_comm]

theorem totalConst_reverse (W : List Seg) : totalConst W.reverse = totalConst W := by
  induction W with
  | nil => rfl
  | cons s ss ih => simp [totalConst, totalConst_append, ih, add_comm]

/-- Unit-slope profile of a segment word: expands each segment `s` into `s.slope` copies of
`s.digit` (ignoring slope-0 finite boundary blocks). -/
def slopeProfile : List Seg → List ℕ
  | [] => []
  | s :: ss => List.replicate s.slope s.digit ++ slopeProfile ss

theorem slopeProfile_length (W : List Seg) : (slopeProfile W).length = totalSlope W := by
  induction W with
  | nil => rfl
  | cons s ss ih => simp [slopeProfile, totalSlope, ih]

theorem slopeProfile_append (xs ys : List Seg) :
    slopeProfile (xs ++ ys) = slopeProfile xs ++ slopeProfile ys := by
  induction xs with
  | nil => rfl
  | cons s ss ih => simp [slopeProfile, ih, List.append_assoc]

theorem slopeProfile_reverse (W : List Seg) :
    slopeProfile W.reverse = (slopeProfile W).reverse := by
  induction W with
  | nil => rfl
  | cons s ss ih =>
    simp [slopeProfile, slopeProfile_append, ih, List.reverse_append, List.reverse_replicate]

theorem firstGrow_eq_slopeProfile_head? (W : List Seg) :
    firstGrow W = (slopeProfile W).head? := by
  induction W with
  | nil => rfl
  | cons s ss ih =>
    simp only [firstGrow, slopeProfile]
    cases hs : s.slope with
    | zero => simp [ih]
    | succ k => simp [List.replicate_succ]

theorem lastGrow_eq_slopeProfile_getLast? (W : List Seg) :
    lastGrow W = (slopeProfile W).getLast? := by
  unfold lastGrow
  rw [firstGrow_eq_slopeProfile_head?, slopeProfile_reverse, List.head?_reverse]

/-- Substitute `m ↦ m + Δ` into every segment of `W`. -/
def shiftSegs : List Seg → ℕ → List Seg
  | [], _ => []
  | s :: ss, Δ => ⟨s.digit, s.slope, s.const + (s.slope : ℤ) * (Δ : ℤ)⟩ :: shiftSegs ss Δ

theorem evalSegs_shiftSegs (W : List Seg) (Δ m : ℕ) :
    evalSegs (shiftSegs W Δ) m = evalSegs W (m + Δ) := by
  induction W with
  | nil => rfl
  | cons s ss ih =>
    have hlen : (⟨s.digit, s.slope, s.const + (s.slope : ℤ) * (Δ : ℤ)⟩ : Seg).lenInt m =
        s.lenInt (m + Δ) := by
      simp only [Seg.lenInt, Nat.cast_add]
      ring
    simp [shiftSegs, evalSegs, Seg.eval, hlen, ih]

theorem totalSlope_shiftSegs (W : List Seg) (Δ : ℕ) :
    totalSlope (shiftSegs W Δ) = totalSlope W := by
  induction W with
  | nil => rfl
  | cons s ss ih => simp [shiftSegs, totalSlope, ih]

theorem totalConst_shiftSegs (W : List Seg) (Δ : ℕ) :
    totalConst (shiftSegs W Δ) = totalConst W + (totalSlope W : ℤ) * (Δ : ℤ) := by
  induction W with
  | nil => simp [shiftSegs, totalConst, totalSlope]
  | cons s ss ih =>
    simp only [shiftSegs, totalConst, totalSlope, ih, Nat.cast_add]
    ring

theorem slopeProfile_shiftSegs (W : List Seg) (Δ : ℕ) :
    slopeProfile (shiftSegs W Δ) = slopeProfile W := by
  induction W with
  | nil => rfl
  | cons s ss ih => simp [shiftSegs, slopeProfile, ih]

theorem evalSegs_length_int {b : ℕ} :
    ∀ {W : List Seg} {m : ℕ}, (∀ s ∈ W, s.SemiWF b) → wordThresh W ≤ m →
      ((evalSegs W m).length : ℤ) = (totalSlope W : ℤ) * (m : ℤ) + totalConst W
  | [], _, _, _ => by simp [evalSegs, totalSlope, totalConst]
  | s :: ss, m, hwf, hm => by
    simp only [wordThresh, max_le_iff] at hm
    have hs : s.SemiWF b := hwf s (List.mem_cons_self ..)
    have hnn : 0 ≤ s.lenInt m := hs.lenInt_nonneg_of_semiWF hm.1
    have ih := evalSegs_length_int (fun x hx => hwf x (List.mem_cons_of_mem s hx)) hm.2
    simp only [evalSegs, List.length_append, Seg.eval, List.length_replicate,
      Nat.cast_add, ih, totalSlope, totalConst]
    rw [Int.toNat_of_nonneg hnn]
    unfold Seg.lenInt
    ring

/-- Coalesce a single segment onto the front of an already-coalesced segment list. -/
def insertSeg (s : Seg) : List Seg → List Seg
  | [] => if s.slope = 0 ∧ s.const ≤ 0 then [] else [s]
  | t :: ts =>
    if s.slope = 0 ∧ s.const ≤ 0 then t :: ts
    else if s.digit = t.digit then
      ⟨s.digit, s.slope + t.slope, s.const + t.const⟩ :: ts
    else s :: t :: ts

/-- Canonicalize a segment list by dropping zero segments and coalescing adjacent equal digits. -/
def coalesceSegs : List Seg → List Seg
  | [] => []
  | s :: ss => insertSeg s (coalesceSegs ss)

/-- Pairwise distinctness of adjacent segment digits. -/
def AdjDistinct : List Seg → Prop
  | [] => True
  | [_] => True
  | s :: t :: ts => s.digit ≠ t.digit ∧ AdjDistinct (t :: ts)

/-- Canonical segment-word invariant: every segment is `WellFormed b` and adjacent segments have
distinct digits. -/
def IsCanonicalWord (b : ℕ) (W : List Seg) : Prop :=
  (∀ s ∈ W, s.WellFormed b) ∧ AdjDistinct W

theorem shiftSegs_adjDistinct :
    ∀ {W : List Seg} (Δ : ℕ), AdjDistinct W → AdjDistinct (shiftSegs W Δ)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, Δ, ⟨hne, hrest⟩ => ⟨hne, shiftSegs_adjDistinct Δ hrest⟩

theorem shiftSegs_canonical {b : ℕ} {W : List Seg} (hcan : IsCanonicalWord b W) (Δ : ℕ) :
    IsCanonicalWord b (shiftSegs W Δ) := by
  refine ⟨?_, shiftSegs_adjDistinct Δ hcan.2⟩
  intro x hx
  induction W with
  | nil => simp [shiftSegs] at hx
  | cons s ss ih =>
    simp only [shiftSegs, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · have hswf := hcan.1 s (List.mem_cons_self ..)
      refine ⟨hswf.1, ?_⟩
      rcases hswf.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by
          have hnn : (0 : ℤ) ≤ (s.slope : ℤ) * (Δ : ℤ) := by positivity
          dsimp
          omega)
    · exact ih ⟨fun z hz => hcan.1 z (List.mem_cons_of_mem s hz),
        match ss with | [] => trivial | _ :: _ => hcan.2.2⟩ hx'

theorem insertSeg_canonical {b : ℕ} {s : Seg} {ts : List Seg}
    (hs : s.SemiWF b) (hts : IsCanonicalWord b ts) :
    IsCanonicalWord b (insertSeg s ts) := by
  rcases hts with ⟨hwf, hch⟩
  cases ts with
  | nil =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp only [insertSeg, h0, and_self, ↓reduceIte]
      exact ⟨fun _ hx => by simp at hx, trivial⟩
    · simp only [insertSeg, h0, ↓reduceIte]
      refine ⟨fun x hx => ?_, trivial⟩
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨hs.1, ?_⟩
      by_cases hsl0 : x.slope = 0
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
  | cons t ts' =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp only [insertSeg, h0, and_self, ↓reduceIte]
      exact ⟨hwf, hch⟩
    · by_cases heq : s.digit = t.digit
      · simp only [insertSeg, h0, heq, ↓reduceIte]
        have ht : t.WellFormed b := hwf t (List.mem_cons_self ..)
        have hm_wf : Seg.WellFormed b ⟨t.digit, s.slope + t.slope, s.const + t.const⟩ := by
          refine ⟨ht.1, ?_⟩
          rcases ht.2 with ht1 | ht2
          · exact Or.inl (by dsimp; omega)
          · rcases hs.2 with hs1 | hs2
            · exact Or.inl (by dsimp; omega)
            · exact Or.inr (by dsimp; omega)
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact hm_wf
          · exact hwf x (List.mem_cons_of_mem t hx')
        · cases ts' with
          | nil => exact trivial
          | cons u us => exact hch
      · simp only [insertSeg, h0, heq, ↓reduceIte]
        have hs_wf : s.WellFormed b := by
          refine ⟨hs.1, ?_⟩
          by_cases hsl0 : s.slope = 0
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
        refine ⟨fun x hx => ?_, ⟨heq, hch⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hs_wf
        · exact hwf x hx'

theorem coalesceSegs_canonical {b : ℕ} :
    ∀ {W : List Seg}, (∀ s ∈ W, s.SemiWF b) → IsCanonicalWord b (coalesceSegs W)
  | [], _ => ⟨fun _ hx => by simp [coalesceSegs] at hx, trivial⟩
  | s :: ss, hwf =>
    insertSeg_canonical (hwf s (List.mem_cons_self ..))
      (coalesceSegs_canonical (fun x hx => hwf x (List.mem_cons_of_mem s hx)))

theorem coalesceSegs_totalSlope {b : ℕ} :
    ∀ {W : List Seg}, (∀ s ∈ W, s.SemiWF b) → totalSlope (coalesceSegs W) = totalSlope W
  | [], _ => rfl
  | s :: ss, hwf => by
    have ih := coalesceSegs_totalSlope (fun x hx => hwf x (List.mem_cons_of_mem s hx))
    simp only [coalesceSegs, totalSlope]
    cases hcs : coalesceSegs ss with
    | nil =>
      rw [hcs] at ih
      by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
      · simp [insertSeg, h0, totalSlope, ← ih]
      · simp [insertSeg, h0, totalSlope, ← ih]
    | cons t ts =>
      rw [hcs] at ih
      by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
      · simp [insertSeg, h0, totalSlope, ← ih]
      · by_cases heq : s.digit = t.digit
        · simp only [insertSeg, h0, heq, ↓reduceIte, totalSlope] at ih ⊢
          omega
        · simp only [insertSeg, h0, heq, ↓reduceIte, totalSlope] at ih ⊢
          omega

theorem coalesceSegs_totalConst {b : ℕ} :
    ∀ {W : List Seg}, (∀ s ∈ W, s.SemiWF b) → totalConst (coalesceSegs W) = totalConst W
  | [], _ => rfl
  | s :: ss, hwf => by
    have hs : s.SemiWF b := hwf s (List.mem_cons_self ..)
    have ih := coalesceSegs_totalConst (fun x hx => hwf x (List.mem_cons_of_mem s hx))
    simp only [coalesceSegs, totalConst]
    cases hcs : coalesceSegs ss with
    | nil =>
      rw [hcs] at ih
      by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
      · have hc0 : s.const = 0 := by rcases hs.2 with h1 | h2 <;> omega
        simp [insertSeg, h0, totalConst, ← ih, hc0]
      · simp [insertSeg, h0, totalConst, ← ih]
    | cons t ts =>
      rw [hcs] at ih
      by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
      · have hc0 : s.const = 0 := by rcases hs.2 with h1 | h2 <;> omega
        simp [insertSeg, h0, totalConst, ← ih, hc0]
      · by_cases heq : s.digit = t.digit
        · simp only [insertSeg, h0, heq, ↓reduceIte, totalConst] at ih ⊢
          omega
        · simp only [insertSeg, h0, heq, ↓reduceIte, totalConst] at ih ⊢
          omega

theorem slopeProfile_insertSeg (s : Seg) (ts : List Seg) :
    slopeProfile (insertSeg s ts) = List.replicate s.slope s.digit ++ slopeProfile ts := by
  cases ts with
  | nil =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp [insertSeg, slopeProfile, h0]
    · simp [insertSeg, slopeProfile, h0]
  | cons t ts' =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp [insertSeg, slopeProfile, h0]
    · by_cases heq : s.digit = t.digit
      · simp only [insertSeg, h0, heq, ↓reduceIte, slopeProfile, List.replicate_add,
          List.append_assoc]
      · simp only [insertSeg, h0, heq, ↓reduceIte, slopeProfile]

/-- `coalesceSegs` preserves `slopeProfile` identically. -/
theorem slopeProfile_coalesceSegs :
    ∀ W : List Seg, slopeProfile (coalesceSegs W) = slopeProfile W
  | [] => rfl
  | s :: ss => by
    simp [coalesceSegs, slopeProfile_insertSeg, slopeProfile, slopeProfile_coalesceSegs ss]

theorem evalSegs_insertSeg {b m : ℕ} {s : Seg} {ts : List Seg}
    (hs : s.SemiWF b) (hsm : 0 ≤ s.lenInt m) (hts : ∀ x ∈ ts, 0 ≤ x.lenInt m) :
    (∀ x ∈ insertSeg s ts, 0 ≤ x.lenInt m) ∧
      evalSegs (insertSeg s ts) m = s.eval m ++ evalSegs ts m := by
  cases ts with
  | nil =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp only [insertSeg, h0, and_self, ↓reduceIte]
      have hc0 : s.const = 0 := by rcases hs.2 with h1 | h2 <;> omega
      have hlen0 : s.lenInt m = 0 := by simp [Seg.lenInt, h0.1, hc0]
      exact ⟨fun _ hx => by simp at hx, by simp [evalSegs, Seg.eval, hlen0]⟩
    · simp only [insertSeg, h0, ↓reduceIte]
      exact ⟨fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hsm,
        by simp [evalSegs]⟩
  | cons t ts' =>
    by_cases h0 : s.slope = 0 ∧ s.const ≤ 0
    · simp only [insertSeg, h0, and_self, ↓reduceIte]
      have hc0 : s.const = 0 := by rcases hs.2 with h1 | h2 <;> omega
      have hlen0 : s.lenInt m = 0 := by simp [Seg.lenInt, h0.1, hc0]
      exact ⟨hts, by simp [Seg.eval, hlen0]⟩
    · by_cases heq : s.digit = t.digit
      · simp only [insertSeg, h0, heq, ↓reduceIte]
        have htm : 0 ≤ t.lenInt m := hts t (List.mem_cons_self ..)
        have hsum_len :
            (⟨t.digit, s.slope + t.slope, s.const + t.const⟩ : Seg).lenInt m =
              s.lenInt m + t.lenInt m := by
          simp only [Seg.lenInt, Nat.cast_add]
          ring
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hsum_len]; omega
          · exact hts x (List.mem_cons_of_mem t hx')
        · simp only [evalSegs, Seg.eval, heq]
          rw [hsum_len, Int.toNat_add hsm htm, List.replicate_add, List.append_assoc]
      · simp only [insertSeg, h0, heq, ↓reduceIte]
        exact ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hsm
          · exact hts x hx', by simp [evalSegs]⟩

/-- `coalesceSegs` preserves exact word instantiation for all `m ≥ wordThresh W`. -/
theorem evalSegs_coalesceSegs {b : ℕ} :
    ∀ {W : List Seg} {m : ℕ}, (∀ s ∈ W, s.SemiWF b) → wordThresh W ≤ m →
      (∀ x ∈ coalesceSegs W, 0 ≤ x.lenInt m) ∧ evalSegs (coalesceSegs W) m = evalSegs W m
  | [], _, _, _ => ⟨fun _ hx => by simp [coalesceSegs] at hx, rfl⟩
  | s :: ss, m, hwf, hm => by
    simp only [wordThresh, max_le_iff] at hm
    have hs : s.SemiWF b := hwf s (List.mem_cons_self ..)
    have hsm : 0 ≤ s.lenInt m := hs.lenInt_nonneg_of_semiWF hm.1
    have ih := evalSegs_coalesceSegs (fun x hx => hwf x (List.mem_cons_of_mem s hx)) hm.2
    have hins := evalSegs_insertSeg hs hsm ih.1
    exact ⟨hins.1, by simp only [coalesceSegs, hins.2, evalSegs, ih.2]⟩

/-- Count leading occurrences of digit `d` in a concrete digit list. -/
def leadCount (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if x = d then 1 + leadCount d xs else 0

theorem leadCount_replicate_append {d : ℕ} :
    ∀ (n : ℕ) {ys : List ℕ}, (∀ y, ys.head? = some y → y ≠ d) →
      leadCount d (List.replicate n d ++ ys) = n
  | 0, ys, hys => by
    cases ys with
    | nil => rfl
    | cons y tl =>
      have hne : y ≠ d := hys y rfl
      simp [leadCount, hne]
  | n + 1, ys, hys => by
    simp [List.replicate_succ, leadCount, leadCount_replicate_append n hys, Nat.add_comm]

theorem head_and_leadCount_canonical {b m : ℕ} {s : Seg} {ss : List Seg}
    (hcan : IsCanonicalWord b (s :: ss)) (hm : wordThresh (s :: ss) ≤ m) :
    (evalSegs (s :: ss) m).head? = some s.digit ∧
      leadCount s.digit (evalSegs (s :: ss) m) = (s.lenInt m).toNat := by
  simp only [wordThresh, max_le_iff] at hm
  have hs : s.WellFormed b := hcan.1 s (List.mem_cons_self ..)
  have hslen : 1 ≤ s.lenInt m := (hs.lenInt_ge_of_thresh hm.1).1
  obtain ⟨k, hk⟩ : ∃ k, (s.lenInt m).toNat = k + 1 := ⟨(s.lenInt m).toNat - 1, by omega⟩
  have hhead : (evalSegs (s :: ss) m).head? = some s.digit := by
    simp [evalSegs, Seg.eval, hk, List.replicate_succ]
  refine ⟨hhead, ?_⟩
  simp only [evalSegs, Seg.eval]
  apply leadCount_replicate_append
  intro y hy
  cases ss with
  | nil => simp [evalSegs] at hy
  | cons t ts =>
    simp only [wordThresh, max_le_iff] at hm
    have ht : t.WellFormed b := hcan.1 t (List.mem_cons_of_mem s (List.mem_cons_self ..))
    have htlen : 1 ≤ t.lenInt m := (ht.lenInt_ge_of_thresh hm.2.1).1
    obtain ⟨kt, hkt⟩ : ∃ kt, (t.lenInt m).toNat = kt + 1 := ⟨(t.lenInt m).toNat - 1, by omega⟩
    simp only [evalSegs, Seg.eval, hkt, List.replicate_succ, List.cons_append,
      List.head?_cons, Option.some.injEq] at hy
    subst hy
    exact Ne.symm hcan.2.1

/-- **Asymptotic Uniqueness of Canonical Symbolic Words**: two canonical segment words whose
concrete instantiations agree for all `m ≥ M` are segment-for-segment identical. -/
theorem canonicalWord_unique {b : ℕ} :
    ∀ {W₁ W₂ : List Seg}, IsCanonicalWord b W₁ → IsCanonicalWord b W₂ →
      (∃ M : ℕ, ∀ m ≥ M, evalSegs W₁ m = evalSegs W₂ m) → W₁ = W₂
  | [], [], _, _, _ => rfl
  | [], t :: ts, _, hcan₂, ⟨M, hM⟩ => by
    exfalso
    let m := max M (wordThresh (t :: ts))
    have heq := hM m (le_max_left M _)
    have hh := (head_and_leadCount_canonical (m := m) hcan₂ (le_max_right M _)).1
    rw [← heq] at hh
    simp [evalSegs] at hh
  | s :: ss, [], hcan₁, _, ⟨M, hM⟩ => by
    exfalso
    let m := max M (wordThresh (s :: ss))
    have heq := hM m (le_max_left M _)
    have hh := (head_and_leadCount_canonical (m := m) hcan₁ (le_max_right M _)).1
    rw [heq] at hh
    simp [evalSegs] at hh
  | s :: ss, t :: ts, hcan₁, hcan₂, ⟨M, hM⟩ => by
    let M₀ := max M (max (wordThresh (s :: ss)) (wordThresh (t :: ts)))
    have hm1_0 : wordThresh (s :: ss) ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm2_0 : wordThresh (t :: ts) ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hm1_1 : wordThresh (s :: ss) ≤ M₀ + 1 := by omega
    have hm2_1 : wordThresh (t :: ts) ≤ M₀ + 1 := by omega
    have heq0 : evalSegs (s :: ss) M₀ = evalSegs (t :: ts) M₀ := hM M₀ (le_max_left _ _)
    have heq1 : evalSegs (s :: ss) (M₀ + 1) = evalSegs (t :: ts) (M₀ + 1) :=
      hM (M₀ + 1) (le_trans (le_max_left _ _) (Nat.le_succ _))
    have hhl1_0 := head_and_leadCount_canonical hcan₁ hm1_0
    have hhl2_0 := head_and_leadCount_canonical hcan₂ hm2_0
    have hdig : s.digit = t.digit := by
      have hh : some s.digit = some t.digit := hhl1_0.1.symm.trans (heq0 ▸ hhl2_0.1)
      exact Option.some.inj hh
    have hlc0 : (s.lenInt M₀).toNat = (t.lenInt M₀).toNat := by
      rw [← hhl1_0.2, heq0, hdig, hhl2_0.2]
    have hhl1_1 := head_and_leadCount_canonical hcan₁ hm1_1
    have hhl2_1 := head_and_leadCount_canonical hcan₂ hm2_1
    have hlc1 : (s.lenInt (M₀ + 1)).toNat = (t.lenInt (M₀ + 1)).toNat := by
      rw [← hhl1_1.2, heq1, hdig, hhl2_1.2]
    have hs_wf : s.WellFormed b := hcan₁.1 s (List.mem_cons_self ..)
    have ht_wf : t.WellFormed b := hcan₂.1 t (List.mem_cons_self ..)
    have hs0_pos : 1 ≤ s.lenInt M₀ :=
      (hs_wf.lenInt_ge_of_thresh (le_trans (le_max_left _ _) hm1_0)).1
    have ht0_pos : 1 ≤ t.lenInt M₀ :=
      (ht_wf.lenInt_ge_of_thresh (le_trans (le_max_left _ _) hm2_0)).1
    have hs1_pos : 1 ≤ s.lenInt (M₀ + 1) :=
      (hs_wf.lenInt_ge_of_thresh (le_trans (le_max_left _ _) hm1_1)).1
    have ht1_pos : 1 ≤ t.lenInt (M₀ + 1) :=
      (ht_wf.lenInt_ge_of_thresh (le_trans (le_max_left _ _) hm2_1)).1
    have hlen0 : s.lenInt M₀ = t.lenInt M₀ := by omega
    have hlen1 : s.lenInt (M₀ + 1) = t.lenInt (M₀ + 1) := by omega
    simp only [Seg.lenInt, Nat.cast_add, Nat.cast_one] at hlen0 hlen1
    have hslope_z : (s.slope : ℤ) = (t.slope : ℤ) := by linarith
    have hslope : s.slope = t.slope := Int.ofNat.inj hslope_z
    have hconst : s.const = t.const := by rw [hslope_z] at hlen0; linarith
    have hst : s = t := by
      cases s; cases t
      simp only [Seg.mk.injEq] at *
      exact ⟨hdig, hslope, hconst⟩
    subst hst
    have hcan₁' : IsCanonicalWord b ss :=
      ⟨fun x hx => hcan₁.1 x (List.mem_cons_of_mem s hx),
       match ss with | [] => trivial | _ :: _ => hcan₁.2.2⟩
    have hcan₂' : IsCanonicalWord b ts :=
      ⟨fun x hx => hcan₂.1 x (List.mem_cons_of_mem s hx),
       match ts with | [] => trivial | _ :: _ => hcan₂.2.2⟩
    have htail : ∃ M', ∀ m ≥ M', evalSegs ss m = evalSegs ts m := by
      refine ⟨M, fun m hm => ?_⟩
      have h := hM m hm
      simp only [evalSegs] at h
      exact List.append_cancel_left h
    rw [canonicalWord_unique hcan₁' hcan₂' htail]

def PairedSeg.lenInt (p : PairedSeg) (m : ℕ) : ℤ :=
  (p.slope : ℤ) * (m : ℤ) + p.const

def PairedSeg.WellFormed (b : ℕ) (p : PairedSeg) : Prop :=
  p.dLo < b ∧ p.dHi < b ∧ (0 < p.slope ∨ 1 ≤ p.const)

def PairedSeg.thresh (p : PairedSeg) : ℕ :=
  (max 0 (2 - p.const)).toNat

theorem PairedSeg.WellFormed.lenInt_ge_of_thresh {b : ℕ} {p : PairedSeg}
    (hp : p.WellFormed b) {m : ℕ} (hm : p.thresh ≤ m) :
    1 ≤ p.lenInt m ∧ (0 < p.slope → 2 ≤ p.lenInt m) := by
  have hs : Seg.WellFormed b ⟨p.dLo, p.slope, p.const⟩ := ⟨hp.1, hp.2.2⟩
  exact hs.lenInt_ge_of_thresh hm

def pairedThresh : List PairedSeg → ℕ
  | [] => 0
  | p :: ps => max p.thresh (pairedThresh ps)

def evalPairedLo : List PairedSeg → ℕ → List ℕ
  | [], _ => []
  | p :: ps, m => List.replicate (p.lenInt m).toNat p.dLo ++ evalPairedLo ps m

def evalPairedHi : List PairedSeg → ℕ → List ℕ
  | [], _ => []
  | p :: ps, m => List.replicate (p.lenInt m).toNat p.dHi ++ evalPairedHi ps m

def pairedSlopeProfile : List PairedSeg → List (ℕ × ℕ)
  | [] => []
  | p :: ps => List.replicate p.slope (p.dLo, p.dHi) ++ pairedSlopeProfile ps

def pairedTotalConst : List PairedSeg → ℤ
  | [] => 0
  | p :: ps => p.const + pairedTotalConst ps

theorem zip_replicate_replicate {α β : Type*} :
    ∀ (n : ℕ) (a : α) (b : β),
      List.zip (List.replicate n a) (List.replicate n b) = List.replicate n (a, b)
  | 0, _, _ => rfl
  | n + 1, a, b => by simp [List.replicate_succ, zip_replicate_replicate n a b]

theorem forall₂_append_aux {α β : Type*} {R : α → β → Prop} :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
      List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hr h₁, h₂ => .cons hr (forall₂_append_aux h₁ h₂)

theorem forall₂_reverse_aux {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R xs.reverse ys.reverse
  | _, _, .nil => .nil
  | _ :: _, _ :: _, .cons hr h => by
    rw [List.reverse_cons, List.reverse_cons]
    exact forall₂_append_aux (forall₂_reverse_aux h) (.cons hr .nil)

theorem zip_reverse_eq :
    ∀ (xs ys : List ℕ), xs.length = ys.length →
      (List.zip xs ys).reverse = List.zip xs.reverse ys.reverse
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    have h' : xs.length = ys.length := by simpa using h
    simp only [List.zip_cons_cons, List.reverse_cons, zip_reverse_eq xs ys h']
    rw [List.zip_append (by simp [h']), List.zip_cons_cons, List.zip_nil_right]

/-- Exact lexicographic co-refinement of two equal-total-length segment lists. -/
def coRefine : List Seg → List Seg → List PairedSeg
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x.slope = y.slope ∧ x.const = y.const then
      ⟨x.digit, y.digit, x.slope, x.const⟩ :: coRefine xs ys
    else if x.slope < y.slope ∨ (x.slope = y.slope ∧ x.const < y.const) then
      ⟨x.digit, y.digit, x.slope, x.const⟩ ::
        coRefine xs (⟨y.digit, y.slope - x.slope, y.const - x.const⟩ :: ys)
    else
      ⟨x.digit, y.digit, y.slope, y.const⟩ ::
        coRefine (⟨x.digit, x.slope - y.slope, x.const - y.const⟩ :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem nonEmpty_wellFormed_total_ne_zero {b : ℕ} {s : Seg} {ss : List Seg}
    (hwf : ∀ x ∈ s :: ss, x.WellFormed b) :
    0 < totalSlope (s :: ss) ∨ 1 ≤ totalConst (s :: ss) := by
  induction ss generalizing s with
  | nil =>
    have hs := hwf s (List.mem_cons_self ..)
    simp only [totalSlope, totalConst, add_zero]
    exact hs.2
  | cons t ts ih =>
    have hs := hwf s (List.mem_cons_self ..)
    have hrec := ih (s := t) (fun x hx => hwf x (List.mem_cons_of_mem s hx))
    simp only [totalSlope, totalConst] at hrec ⊢
    rcases hs.2 with hs1 | hs2
    · exact Or.inl (by omega)
    · rcases hrec with hr1 | hr2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- Complete soundness of `coRefine`: emits well-formed paired segments, zips `slopeProfile`
identically, and expands to `evalSegs xs m` and `evalSegs ys m` for all `m ≥ pairedThresh`. -/
theorem coRefine_spec {b : ℕ} :
    ∀ (xs ys : List Seg),
      (∀ x ∈ xs, x.WellFormed b) →
      (∀ y ∈ ys, y.WellFormed b) →
      totalSlope xs = totalSlope ys →
      totalConst xs = totalConst ys →
      (∀ p ∈ coRefine xs ys, p.WellFormed b) ∧
      pairedSlopeProfile (coRefine xs ys) = List.zip (slopeProfile xs) (slopeProfile ys) ∧
      (∀ m : ℕ, pairedThresh (coRefine xs ys) ≤ m →
        (∀ x ∈ xs, 1 ≤ x.lenInt m) ∧
        (∀ y ∈ ys, 1 ≤ y.lenInt m) ∧
        evalPairedLo (coRefine xs ys) m = evalSegs xs m ∧
        evalPairedHi (coRefine xs ys) m = evalSegs ys m)
  | [], [], _, _, _, _ => by
    simp [coRefine, pairedSlopeProfile, slopeProfile, evalPairedLo, evalPairedHi, evalSegs]
  | [], y :: ys, _, hywf, hsl, hco => by
    exfalso
    have hne := nonEmpty_wellFormed_total_ne_zero hywf
    have hsl0 : totalSlope [] = 0 := rfl
    have hco0 : totalConst [] = 0 := rfl
    rw [hsl0] at hsl
    rw [hco0] at hco
    omega
  | x :: xs, [], hxwf, _, hsl, hco => by
    exfalso
    have hne := nonEmpty_wellFormed_total_ne_zero hxwf
    have hsl0 : totalSlope [] = 0 := rfl
    have hco0 : totalConst [] = 0 := rfl
    rw [hsl0] at hsl
    rw [hco0] at hco
    omega
  | x :: xs, y :: ys, hxwf, hywf, hsl, hco => by
    have hx : x.WellFormed b := hxwf x (List.mem_cons_self ..)
    have hy : y.WellFormed b := hywf y (List.mem_cons_self ..)
    have hxs : ∀ z ∈ xs, z.WellFormed b := fun z hz => hxwf z (List.mem_cons_of_mem x hz)
    have hys : ∀ z ∈ ys, z.WellFormed b := fun z hz => hywf z (List.mem_cons_of_mem y hz)
    rw [coRefine]
    by_cases heq : x.slope = y.slope ∧ x.const = y.const
    · simp only [heq, and_self, ↓reduceIte]
      simp only [totalSlope, totalConst, heq.1, heq.2] at hsl hco
      have ih := coRefine_spec xs ys hxs hys (by omega) (by omega)
      let p₀ : PairedSeg := ⟨x.digit, y.digit, y.slope, y.const⟩
      have hp : p₀.WellFormed b := ⟨hx.1, hy.1, hy.2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro p hp_mem
        rcases List.mem_cons.mp hp_mem with rfl | hp'
        · exact hp
        · exact ih.1 p hp'
      · simp only [pairedSlopeProfile, slopeProfile, heq.1, ih.2.1]
        rw [List.zip_append (by simp), zip_replicate_replicate]
      · intro m hmp
        simp only [pairedThresh, max_le_iff] at hmp
        have hp_pos : 1 ≤ p₀.lenInt m := (hp.lenInt_ge_of_thresh hmp.1).1
        have hy_pos : 1 ≤ y.lenInt m := hp_pos
        have hx_pos : 1 ≤ x.lenInt m := by
          dsimp [p₀, PairedSeg.lenInt] at hp_pos
          simpa [Seg.lenInt, heq.1, heq.2] using hp_pos
        have ihm := ih.2.2 m hmp.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx_pos
          · exact ihm.1 z hz'
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hy_pos
          · exact ihm.2.1 z hz'
        · simp [evalPairedLo, evalSegs, Seg.eval, PairedSeg.lenInt, Seg.lenInt,
            heq.1, heq.2, ihm.2.2.1]
        · simp [evalPairedHi, evalSegs, Seg.eval, PairedSeg.lenInt, Seg.lenInt, ihm.2.2.2]
    · simp only [heq, ↓reduceIte]
      by_cases hlt : x.slope < y.slope ∨ (x.slope = y.slope ∧ x.const < y.const)
      · simp only [hlt, ↓reduceIte]
        let yRem : Seg := ⟨y.digit, y.slope - x.slope, y.const - x.const⟩
        have hxsl_le : x.slope ≤ y.slope := by omega
        have hyRem_wf : yRem.WellFormed b := by
          refine ⟨hy.1, ?_⟩
          rcases hlt with h1 | ⟨_, h2⟩
          · exact Or.inl (by dsimp [yRem]; omega)
          · exact Or.inr (by dsimp [yRem]; omega)
        have hsl' : totalSlope xs = totalSlope (yRem :: ys) := by
          simp only [totalSlope, yRem] at hsl ⊢
          omega
        have hco' : totalConst xs = totalConst (yRem :: ys) := by
          simp only [totalConst, yRem] at hco ⊢
          omega
        have ih := coRefine_spec xs (yRem :: ys) hxs
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hyRem_wf
            · exact hys z hz') hsl' hco'
        let p₀ : PairedSeg := ⟨x.digit, y.digit, x.slope, x.const⟩
        have hp : p₀.WellFormed b := ⟨hx.1, hy.1, hx.2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p hp_mem
          rcases List.mem_cons.mp hp_mem with rfl | hp'
          · exact hp
          · exact ih.1 p hp'
        · have hrep : List.replicate y.slope y.digit =
              List.replicate x.slope y.digit ++ List.replicate (y.slope - x.slope) y.digit := by
            rw [← List.replicate_add, Nat.add_sub_of_le hxsl_le]
          simp only [pairedSlopeProfile, slopeProfile, yRem, ih.2.1]
          rw [hrep, List.append_assoc, List.zip_append (by simp), zip_replicate_replicate]
        · intro m hmp
          simp only [pairedThresh, max_le_iff] at hmp
          have hx_pos : 1 ≤ x.lenInt m := (hp.lenInt_ge_of_thresh hmp.1).1
          have ihm := ih.2.2 m hmp.2
          have hyRem_pos : 1 ≤ yRem.lenInt m := ihm.2.1 yRem (List.mem_cons_self ..)
          have hy_split : y.lenInt m = x.lenInt m + yRem.lenInt m := by
            simp only [Seg.lenInt, yRem, Nat.cast_sub hxsl_le]
            ring
          have hy_pos : 1 ≤ y.lenInt m := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx_pos
            · exact ihm.1 z hz'
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hy_pos
            · exact ihm.2.1 z (List.mem_cons_of_mem yRem hz')
          · dsimp only [evalPairedLo]
            rw [ihm.2.2.1]
            simp [evalSegs, Seg.eval, PairedSeg.lenInt, Seg.lenInt]
          · have htoNat : (y.lenInt m).toNat = (x.lenInt m).toNat + (yRem.lenInt m).toNat := by
              rw [hy_split]
              exact Int.toNat_add (by omega) (by omega)
            dsimp only [evalPairedHi]
            rw [ihm.2.2.2]
            simp only [evalSegs, Seg.eval, htoNat, List.replicate_add, List.append_assoc]
            rfl
      · simp only [hlt, ↓reduceIte]
        let xRem : Seg := ⟨x.digit, x.slope - y.slope, x.const - y.const⟩
        have hysl_le : y.slope ≤ x.slope := by omega
        have hxRem_wf : xRem.WellFormed b := by
          refine ⟨hx.1, ?_⟩
          by_cases h1 : y.slope < x.slope
          · exact Or.inl (by dsimp [xRem]; omega)
          · exact Or.inr (by dsimp [xRem]; omega)
        have hsl' : totalSlope (xRem :: xs) = totalSlope ys := by
          simp only [totalSlope, xRem] at hsl ⊢
          omega
        have hco' : totalConst (xRem :: xs) = totalConst ys := by
          simp only [totalConst, xRem] at hco ⊢
          omega
        have ih := coRefine_spec (xRem :: xs) ys
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hxRem_wf
            · exact hxs z hz') hys hsl' hco'
        let p₀ : PairedSeg := ⟨x.digit, y.digit, y.slope, y.const⟩
        have hp : p₀.WellFormed b := ⟨hx.1, hy.1, hy.2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro p hp_mem
          rcases List.mem_cons.mp hp_mem with rfl | hp'
          · exact hp
          · exact ih.1 p hp'
        · have hrep : List.replicate x.slope x.digit =
              List.replicate y.slope x.digit ++ List.replicate (x.slope - y.slope) x.digit := by
            rw [← List.replicate_add, Nat.add_sub_of_le hysl_le]
          simp only [pairedSlopeProfile, slopeProfile, xRem, ih.2.1]
          rw [hrep, List.append_assoc, List.zip_append (by simp), zip_replicate_replicate]
        · intro m hmp
          simp only [pairedThresh, max_le_iff] at hmp
          have hy_pos : 1 ≤ y.lenInt m := (hp.lenInt_ge_of_thresh hmp.1).1
          have ihm := ih.2.2 m hmp.2
          have hxRem_pos : 1 ≤ xRem.lenInt m := ihm.1 xRem (List.mem_cons_self ..)
          have hx_split : x.lenInt m = y.lenInt m + xRem.lenInt m := by
            simp only [Seg.lenInt, xRem, Nat.cast_sub hysl_le]
            ring
          have hx_pos : 1 ≤ x.lenInt m := by omega
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hx_pos
            · exact ihm.1 z (List.mem_cons_of_mem xRem hz')
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hy_pos
            · exact ihm.2.1 z hz'
          · have htoNat : (x.lenInt m).toNat = (y.lenInt m).toNat + (xRem.lenInt m).toNat := by
              rw [hx_split]
              exact Int.toNat_add (by omega) (by omega)
            dsimp only [evalPairedLo]
            rw [ihm.2.2.1]
            simp only [evalSegs, Seg.eval, htoNat, List.replicate_add, List.append_assoc]
            rfl
          · dsimp only [evalPairedHi]
            rw [ihm.2.2.2]
            simp [evalSegs, Seg.eval, PairedSeg.lenInt, Seg.lenInt]
termination_by xs ys => xs.length + ys.length

/-- Symbolic LSB addition on a single `PairedSeg` with incoming carry `c`. -/
def symAddOne (b : ℕ) (p : PairedSeg) (c : ℕ) : List Seg × ℕ :=
  let s := p.dLo + p.dHi
  if s = b - 1 then
    ([⟨(b - 1) * (1 - c), p.slope, p.const⟩], c)
  else if s < b - 1 then
    ([⟨s + c, 0, 1⟩, ⟨s, p.slope, p.const - 1⟩], 0)
  else
    ([⟨s + c - b, 0, 1⟩, ⟨s + 1 - b, p.slope, p.const - 1⟩], 1)

/-- Symbolic LSB addition across a list of paired segments. -/
def symAddPaired (b : ℕ) : List PairedSeg → ℕ → List Seg × ℕ
  | [], c => ([], c)
  | p :: ps, c =>
    let r₁ := symAddOne b p c
    let r₂ := symAddPaired b ps r₁.2
    (r₁.1 ++ r₂.1, r₂.2)

theorem symAddOne_spec {b : ℕ} (hb : 2 ≤ b) {p : PairedSeg} (hp : p.WellFormed b)
    {c : ℕ} (hc : c ≤ 1) :
    let r := symAddOne b p c
    (∀ s ∈ r.1, s.SemiWF b) ∧
    r.2 ≤ 1 ∧
    totalSlope r.1 = p.slope ∧
    totalConst r.1 = p.const ∧
    slopeProfile r.1 = List.replicate p.slope (steadyPairDigit b p.dLo p.dHi c) ∧
    (∀ m : ℕ, p.thresh ≤ m →
      (∀ s ∈ r.1, 0 ≤ s.lenInt m) ∧
      addLSBAux b (List.replicate (p.lenInt m).toNat p.dLo)
        (List.replicate (p.lenInt m).toNat p.dHi) c = (evalSegs r.1 m, r.2)) := by
  have hdLo := hp.1
  have hdHi := hp.2.1
  dsimp only
  unfold symAddOne
  by_cases hprop : p.dLo + p.dHi = b - 1
  · simp only [hprop, ↓reduceIte]
    refine ⟨?_, hc, ?_, ?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      have hlt : (b - 1) * (1 - c) < b := by
        have hle : (b - 1) * (1 - c) ≤ (b - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
        omega
      exact ⟨hlt, hp.2.2.imp (by dsimp; omega) (by dsimp; omega)⟩
    · simp [totalSlope]
    · simp [totalConst]
    · simp [slopeProfile, steadyPairDigit, hprop]
    · intro m hm
      have hp_pos : 1 ≤ p.lenInt m := (hp.lenInt_ge_of_thresh hm).1
      refine ⟨fun s hs => ?_, ?_⟩
      · simp only [List.mem_singleton] at hs
        subst hs
        simpa [Seg.lenInt, PairedSeg.lenInt] using le_trans (by omega) hp_pos
      · rw [addLSBAux_replicate_prop hb hprop hc]
        simp [evalSegs, Seg.eval, Seg.lenInt, PairedSeg.lenInt]
  · simp only [hprop, ↓reduceIte]
    by_cases habs : p.dLo + p.dHi < b - 1
    · simp only [habs, ↓reduceIte]
      refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
        · refine ⟨by dsimp; omega, ?_⟩
          rcases hp.2.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp; omega)
      · simp [totalSlope]
      · simp [totalConst]
      · have hnot : ¬ b ≤ p.dLo + p.dHi := by omega
        simp [slopeProfile, steadyPairDigit, hprop, hnot,
          Nat.mod_eq_of_lt (by omega : p.dLo + p.dHi < b)]
      · intro m hm
        have hp_pos : 1 ≤ p.lenInt m := (hp.lenInt_ge_of_thresh hm).1
        have hL : 1 ≤ (p.lenInt m).toNat := by omega
        have hsub : ((p.slope : ℤ) * (m : ℤ) + (p.const - 1)).toNat = (p.lenInt m).toNat - 1 := by
          unfold PairedSeg.lenInt; omega
        refine ⟨fun s hs => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · simp [Seg.lenInt]
          · simp only [Seg.lenInt, PairedSeg.lenInt] at hp_pos ⊢
            omega
        · rw [addLSBAux_replicate_absorb hb habs hc hL]
          simp only [evalSegs, Seg.eval, Seg.lenInt]
          rw [hsub]
          simp [PairedSeg.lenInt]
    · simp only [habs, ↓reduceIte]
      have hgen : b ≤ p.dLo + p.dHi := by omega
      refine ⟨?_, by omega, ?_, ?_, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
        · refine ⟨by dsimp; omega, ?_⟩
          rcases hp.2.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by dsimp; omega)
      · simp [totalSlope]
      · simp [totalConst]
      · have hmod : (p.dLo + p.dHi + 1) % b = p.dLo + p.dHi + 1 - b := by
          have hsplit : p.dLo + p.dHi + 1 = (p.dLo + p.dHi + 1 - b) + b := by omega
          have hrem : p.dLo + p.dHi + 1 - b < b := by omega
          conv_lhs => rw [hsplit]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
        simp [slopeProfile, steadyPairDigit, hprop, hgen, hmod]
      · intro m hm
        have hp_pos : 1 ≤ p.lenInt m := (hp.lenInt_ge_of_thresh hm).1
        have hL : 1 ≤ (p.lenInt m).toNat := by omega
        have hsub : ((p.slope : ℤ) * (m : ℤ) + (p.const - 1)).toNat = (p.lenInt m).toNat - 1 := by
          unfold PairedSeg.lenInt; omega
        refine ⟨fun s hs => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · simp [Seg.lenInt]
          · simp only [Seg.lenInt, PairedSeg.lenInt] at hp_pos ⊢
            omega
        · rw [addLSBAux_replicate_gen hb hdLo hdHi hgen hc hL]
          simp only [evalSegs, Seg.eval, Seg.lenInt]
          rw [hsub]
          simp [PairedSeg.lenInt]

theorem forall₂_replicate_steadyPairDigit (b dLo dHi c : ℕ) (hc : c ≤ 1) :
    ∀ n : ℕ,
      List.Forall₂ (fun pair outDig => ∃ cIn ≤ 1, outDig = steadyPairDigit b pair.1 pair.2 cIn)
        (List.replicate n (dLo, dHi))
        (List.replicate n (steadyPairDigit b dLo dHi c))
  | 0 => List.Forall₂.nil
  | n + 1 => List.Forall₂.cons ⟨c, hc, rfl⟩ (forall₂_replicate_steadyPairDigit b dLo dHi c hc n)

theorem symAddPaired_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (ps : List PairedSeg) (c : ℕ),
      (∀ p ∈ ps, p.WellFormed b) → c ≤ 1 →
      let r := symAddPaired b ps c
      (∀ s ∈ r.1, s.SemiWF b) ∧
      r.2 ≤ 1 ∧
      totalSlope r.1 = (pairedSlopeProfile ps).length ∧
      totalConst r.1 = pairedTotalConst ps ∧
      List.Forall₂ (fun pair outDig => ∃ cIn ≤ 1, outDig = steadyPairDigit b pair.1 pair.2 cIn)
        (pairedSlopeProfile ps) (slopeProfile r.1) ∧
      (∀ m : ℕ, pairedThresh ps ≤ m →
        (∀ s ∈ r.1, 0 ≤ s.lenInt m) ∧
        addLSBAux b (evalPairedLo ps m) (evalPairedHi ps m) c = (evalSegs r.1 m, r.2))
  | [], c, _, hc => by
    simp [symAddPaired, totalSlope, pairedSlopeProfile, totalConst, pairedTotalConst,
      slopeProfile, evalPairedLo, evalPairedHi, addLSBAux, evalSegs, hc]
  | p :: ps, c, hpwf, hc => by
    have hp : p.WellFormed b := hpwf p (List.mem_cons_self ..)
    have hps : ∀ q ∈ ps, q.WellFormed b := fun q hq => hpwf q (List.mem_cons_of_mem p hq)
    have h1 := symAddOne_spec hb hp hc
    have ih := symAddPaired_spec hb ps (symAddOne b p c).2 hps h1.2.1
    refine ⟨?_, ih.2.1, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · exact h1.1 s hs1
      · exact ih.1 s hs2
    · simp [symAddPaired, totalSlope_append, h1.2.2.1, ih.2.2.1, pairedSlopeProfile]
    · simp [symAddPaired, totalConst_append, h1.2.2.2.1, ih.2.2.2.1, pairedTotalConst]
    · simp only [symAddPaired, slopeProfile_append, pairedSlopeProfile, h1.2.2.2.2.1]
      exact forall₂_append_aux
        (forall₂_replicate_steadyPairDigit b p.dLo p.dHi c hc p.slope)
        ih.2.2.2.2.1
    · intro m hm
      simp only [pairedThresh, max_le_iff] at hm
      have hm1 := h1.2.2.2.2.2 m hm.1
      have hm2 := ih.2.2.2.2.2 m hm.2
      refine ⟨?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs1 | hs2
        · exact hm1.1 s hs1
        · exact hm2.1 s hs2
      · dsimp only [symAddPaired, evalPairedLo, evalPairedHi]
        rw [addLSBAux_append b _ _ _ _ c (by simp)]
        dsimp only
        rw [hm1.2]
        dsimp only
        rw [hm2.2, evalSegs_append]

/-- Raw uncoalesced MSB segment output of one symbolic reverse-and-add step. -/
def symRevAddRaw (b : ℕ) (W : List Seg) : List Seg × ℕ :=
  let ps := coRefine W.reverse W
  let r := symAddPaired b ps 0
  let top := if r.2 = 0 then [] else [⟨1, 0, 1⟩]
  (top ++ r.1.reverse, r.2)

/-- Canonicalized symbolic reverse-and-add step `(W', overflow)` in base `b`. -/
def symRevAddStep (b : ℕ) (W : List Seg) : List Seg × ℕ :=
  let raw := symRevAddRaw b W
  (coalesceSegs raw.1, raw.2)

/-- Parameter threshold guaranteeing exact agreement between `symRevAddStep` and `revAddWord`. -/
def symStepThresh (b : ℕ) (W : List Seg) : ℕ :=
  max (wordThresh W)
    (max (pairedThresh (coRefine W.reverse W))
      (wordThresh (symRevAddRaw b W).1))

theorem symRevAddStep_spec {b : ℕ} (hb : 2 ≤ b) {W : List Seg}
    (hwf : ∀ s ∈ W, s.WellFormed b) :
    let nxt := symRevAddStep b W
    IsCanonicalWord b nxt.1 ∧
    nxt.2 ≤ 1 ∧
    totalSlope nxt.1 = totalSlope W ∧
    totalConst nxt.1 = totalConst W + (nxt.2 : ℤ) ∧
    List.Forall₂ (fun pair outDig => ∃ cIn ≤ 1, outDig = steadyPairDigit b pair.1 pair.2 cIn)
      (List.zip (slopeProfile W) (slopeProfile W).reverse) (slopeProfile nxt.1) ∧
    (∀ m : ℕ, symStepThresh b W ≤ m →
      evalSegs nxt.1 m = revAddWord b (evalSegs W m) ∧
      nxt.2 = stepOverflow b (evalSegs W m)) := by
  have hrev_wf : ∀ s ∈ W.reverse, s.WellFormed b :=
    fun s hs => hwf s (List.mem_reverse.mp hs)
  have hcr := coRefine_spec W.reverse W hrev_wf hwf
    (totalSlope_reverse W) (totalConst_reverse W)
  have hadd := symAddPaired_spec hb (coRefine W.reverse W) 0 hcr.1 (by omega)
  let r := symAddPaired b (coRefine W.reverse W) 0
  let top : List Seg := if r.2 = 0 then [] else [⟨1, 0, 1⟩]
  have hraw_semi : ∀ s ∈ top ++ r.1.reverse, s.SemiWF b := by
    intro s hs
    rcases List.mem_append.mp hs with htop | hrev
    · dsimp [top] at htop
      split_ifs at htop with h0
      · simp at htop
      · simp only [List.mem_singleton] at htop
        subst htop
        exact ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩
    · exact hadd.1 s (List.mem_reverse.mp hrev)
  have hcan : IsCanonicalWord b (symRevAddStep b W).1 :=
    coalesceSegs_canonical hraw_semi
  have htop_sl : totalSlope top = 0 := by
    dsimp [top]; split_ifs <;> simp [totalSlope]
  have htop_co : totalConst top = (r.2 : ℤ) := by
    have hr2 : r.2 ≤ 1 := hadd.2.1
    dsimp [top]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr2 with hr0 | hr1
    · simp [hr0, totalConst]
    · simp [hr1, totalConst]
  have htop_prof : slopeProfile top = [] := by
    dsimp [top]; split_ifs <;> simp [slopeProfile]
  have hsl_eq : totalSlope (symRevAddStep b W).1 = totalSlope W := by
    change totalSlope (coalesceSegs (top ++ r.1.reverse)) = totalSlope W
    rw [coalesceSegs_totalSlope hraw_semi, totalSlope_append, htop_sl, Nat.zero_add,
      totalSlope_reverse, hadd.2.2.1, hcr.2.1, slopeProfile_reverse]
    simp [List.length_zip, slopeProfile_length]
  have hco_eq : totalConst (symRevAddStep b W).1 = totalConst W + ((symRevAddStep b W).2 : ℤ) := by
    change totalConst (coalesceSegs (top ++ r.1.reverse)) = totalConst W + (r.2 : ℤ)
    -- Compute pairedTotalConst via evalSegs_length_int at large m
    let m₀ := max (wordThresh W) (pairedThresh (coRefine W.reverse W))
    have hc_m := hcr.2.2 m₀ (le_max_right _ _)
    have ha_m := hadd.2.2.2.2.2 m₀ (le_max_right _ _)
    have hsemi_W : ∀ s ∈ W, s.SemiWF b := fun s hs => (hwf s hs).semiWF
    have hlen_W : ((evalSegs W m₀).length : ℤ) = (totalSlope W : ℤ) * (m₀ : ℤ) + totalConst W :=
      evalSegs_length_int hsemi_W (le_max_left _ _)
    have hlen_r1 : (evalSegs r.1 m₀).length = (evalSegs W m₀).length := by
      have h1 := congrArg (fun p => p.1.length) ha_m.2
      dsimp at h1
      rw [← h1, addLSBAux_length b _ _ 0 (by rw [hc_m.2.2.1, hc_m.2.2.2, ← evalSegs_reverse]; simp),
        hc_m.2.2.1, ← evalSegs_reverse, List.length_reverse]
    have hlen_r1_int : ((evalSegs r.1 m₀).length : ℤ) =
        (totalSlope r.1 : ℤ) * (m₀ : ℤ) + totalConst r.1 := by
      -- Prove directly by summing over r.1 using ha_m.1 (0 ≤ s.lenInt m₀)
      have haux : ∀ (L : List Seg), (∀ s ∈ L, 0 ≤ s.lenInt m₀) →
          ((evalSegs L m₀).length : ℤ) = (totalSlope L : ℤ) * (m₀ : ℤ) + totalConst L := by
        intro L hL
        induction L with
        | nil => simp [evalSegs, totalSlope, totalConst]
        | cons s ss ih =>
          have hs0 := hL s (List.mem_cons_self ..)
          have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem s hx))
          simp only [evalSegs, List.length_append, Seg.eval, List.length_replicate,
            Nat.cast_add, ih', totalSlope, totalConst]
          rw [Int.toNat_of_nonneg hs0]
          unfold Seg.lenInt
          ring
      exact haux r.1 ha_m.1
    have hr1_sl : totalSlope r.1 = totalSlope W := by
      rw [hadd.2.2.1, hcr.2.1, slopeProfile_reverse]
      simp [List.length_zip, slopeProfile_length]
    have hr1_co : totalConst r.1 = totalConst W := by
      rw [hlen_r1, hr1_sl] at hlen_r1_int
      linarith
    rw [coalesceSegs_totalConst hraw_semi, totalConst_append, htop_co,
      totalConst_reverse, hr1_co]
    ring
  have hprof_f2 :
      List.Forall₂ (fun pair outDig => ∃ cIn ≤ 1, outDig = steadyPairDigit b pair.1 pair.2 cIn)
        (List.zip (slopeProfile W) (slopeProfile W).reverse)
        (slopeProfile (symRevAddStep b W).1) := by
    change List.Forall₂ _ _ (slopeProfile (coalesceSegs (top ++ r.1.reverse)))
    rw [slopeProfile_coalesceSegs, slopeProfile_append, htop_prof, List.nil_append,
      slopeProfile_reverse]
    have hf := hadd.2.2.2.2.1
    rw [hcr.2.1, slopeProfile_reverse] at hf
    have hf_rev := forall₂_reverse_aux hf
    have hzip_rev : (List.zip (slopeProfile W).reverse (slopeProfile W)).reverse =
        List.zip (slopeProfile W) (slopeProfile W).reverse := by
      rw [zip_reverse_eq _ _ (by simp), List.reverse_reverse]
    rw [hzip_rev] at hf_rev
    exact hf_rev.imp (fun {pair outDig} ⟨cIn, hc, heq⟩ =>
      ⟨cIn, hc, by rw [heq, steadyPairDigit_comm]⟩)
  refine ⟨hcan, hadd.2.1, hsl_eq, hco_eq, hprof_f2, ?_⟩
  intro m hm
  simp only [symStepThresh, max_le_iff] at hm
  have hc_m := hcr.2.2 m hm.2.1
  have ha_m := hadd.2.2.2.2.2 m hm.2.1
  have hadd_eq : addLSBAux b (evalSegs W m).reverse (evalSegs W m) 0 = (evalSegs r.1 m, r.2) := by
    rw [evalSegs_reverse, ← hc_m.2.2.1, ← hc_m.2.2.2]
    exact ha_m.2
  have hov_eq : r.2 = stepOverflow b (evalSegs W m) := by
    unfold stepOverflow
    rw [hadd_eq]
  have hcoal_eq := (evalSegs_coalesceSegs hraw_semi hm.2.2).2
  refine ⟨?_, hov_eq⟩
  change evalSegs (coalesceSegs (top ++ r.1.reverse)) m = revAddWord b (evalSegs W m)
  rw [hcoal_eq, evalSegs_append, ← evalSegs_reverse]
  unfold revAddWord
  rw [hadd_eq]
  have hr2 : r.2 ≤ 1 := hadd.2.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr2 with hr0 | hr1
  · dsimp [top]
    simp [hr0, evalSegs, finishMSB]
  · dsimp [top]
    simp [hr1, evalSegs, Seg.eval, Seg.lenInt, finishMSB]

/-- Iterate `symRevAddStep b` `t` times, returning the canonical symbolic word at step `t`. -/
def symWordIter (b : ℕ) : ℕ → List Seg → List Seg
  | 0, W => W
  | t + 1, W => symWordIter b t (symRevAddStep b W).1

theorem symWordIter_succ (b : ℕ) :
    ∀ (t : ℕ) (W : List Seg),
      symWordIter b (t + 1) W = (symRevAddStep b (symWordIter b t W)).1
  | 0, _ => rfl
  | t + 1, W => symWordIter_succ b t (symRevAddStep b W).1

theorem head?_getD_eq_getElem_zero :
    ∀ (L : List ℕ) (h : 0 < L.length), L.head?.getD 0 = L[0]'h
  | [], h => by simp at h
  | _ :: _, _ => rfl

/-- Symbolic overflow `λ_t ∈ {0, 1}` at step `t`. -/
def symOverflowAt (b : ℕ) (t : ℕ) (W : List Seg) : ℕ :=
  (symRevAddStep b (symWordIter b t W)).2

theorem symWordIter_spec {b : ℕ} (hb : 2 ≤ b) :
    ∀ (t : ℕ) {W : List Seg}, IsCanonicalWord b W →
      IsCanonicalWord b (symWordIter b t W) ∧
      totalSlope (symWordIter b t W) = totalSlope W ∧
      totalConst (symWordIter b t W) =
        totalConst W + ∑ s ∈ Finset.range t, (symOverflowAt b s W : ℤ) ∧
      (slopeProfile (symWordIter b t W)).length = (slopeProfile W).length ∧
      (∃ M : ℕ, ∀ m ≥ M,
        evalSegs (symWordIter b t W) m = (revAddWord b)^[t] (evalSegs W m) ∧
        ∀ s < t, symOverflowAt b s W = stepOverflow b ((revAddWord b)^[s] (evalSegs W m)))
  | 0, W, hcan => by
    exact ⟨hcan, rfl, by simp [symWordIter], rfl, ⟨0, fun _ _ => ⟨rfl, fun _ hs => by omega⟩⟩⟩
  | t + 1, W, hcan => by
    have h1 := symRevAddStep_spec hb hcan.1
    have ih := symWordIter_spec hb t h1.1
    refine ⟨ih.1, ?_, ?_, ?_, ?_⟩
    · rw [symWordIter, ih.2.1, h1.2.2.1]
    · simp only [symWordIter, ih.2.2.1, h1.2.2.2.1]
      rw [Finset.sum_range_succ']
      simp only [symOverflowAt, symWordIter]
      ring
    · rw [slopeProfile_length, symWordIter, ih.2.1, h1.2.2.1, ← slopeProfile_length]
    · rcases ih.2.2.2.2 with ⟨M₁, hM₁⟩
      refine ⟨max M₁ (symStepThresh b W), fun m hm => ?_⟩
      simp only [max_le_iff] at hm
      have hs0 := h1.2.2.2.2.2 m hm.2
      have hrec := hM₁ m hm.1
      refine ⟨?_, ?_⟩
      · rw [symWordIter, hrec.1, hs0.1, Function.iterate_succ_apply]
      · intro s hs
        cases s with
        | zero =>
          simpa [symOverflowAt, symWordIter] using hs0.2
        | succ s' =>
          have hs' : s' < t := by omega
          have hr := hrec.2 s' hs'
          rw [Function.iterate_succ_apply, ← hs0.1]
          simpa [symOverflowAt, symWordIter] using hr

/-! ## 4. Unfolded `k`-Run Periodic Templates, Lemma 2.1, & Theorem 1 (Band Rigidity) -/

theorem evalSegs_blockToSegs (blk : List ℕ) (m : ℕ) :
    evalSegs (blockToSegs blk) m = blk := by
  induction blk with
  | nil => rfl
  | cons d ds ih => simp [blockToSegs, evalSegs, Seg.eval, Seg.lenInt, ih]

theorem totalSlope_blockToSegs (blk : List ℕ) : totalSlope (blockToSegs blk) = 0 := by
  induction blk with
  | nil => rfl
  | cons _ ds ih => simp [blockToSegs, totalSlope, ih]

theorem slopeProfile_blockToSegs (blk : List ℕ) : slopeProfile (blockToSegs blk) = [] := by
  induction blk with
  | nil => rfl
  | cons _ ds ih => simp [blockToSegs, slopeProfile, ih]

theorem blockToSegs_semiWF {b : ℕ} {blk : List ℕ} (h : ∀ d ∈ blk, d < b) :
    ∀ s ∈ blockToSegs blk, s.SemiWF b := by
  induction blk with
  | nil => intro _ hs; simp [blockToSegs] at hs
  | cons d ds ih =>
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact ⟨h d (List.mem_cons_self ..), Or.inr (by dsimp; omega)⟩
    · exact ih (fun x hx => h x (List.mem_cons_of_mem d hx)) s hs'

/-- Canonical coalesced symbolic word `W_0` of `T`. -/
def KRunTemplate.canonSegs (T : KRunTemplate) : List Seg :=
  coalesceSegs T.toRawSegs

/-- **All-Time Lychrel Induction Lemma (`charter.md` §2.2)**: every valid closed `k`-run template
avoiding palindromes across `0 ≤ t < p` generates an infinite family of base-`b` Lychrel numbers
for all `m ≥ m_0`. -/
theorem KRunTemplate.all_lychrel {T : KRunTemplate} {p Δ : ℕ}
    (hL : T.IsLychrelTemplate p Δ) :
    ∀ m ≥ T.m0, IsLychrelNat T.b (T.evalNat m) := by
  rcases hL with ⟨_, ⟨hp, hΔ, hcl⟩, hnopal⟩
  have hmul : ∀ q m : ℕ, T.m0 ≤ m →
      (revAddStep T.b)^[p * q] (T.evalNat m) = T.evalNat (m + Δ * q) := by
    intro q
    induction q with
    | zero => intro m _; simp
    | succ q ih =>
      intro m hm
      rw [Nat.mul_succ, Function.iterate_add_apply, hcl m hm, ih (m + Δ) (by omega)]
      ring_nf
  intro m hm N
  have hN : N = N % p + p * (N / p) := by
    have := Nat.div_add_mod N p
    omega
  rw [hN, Function.iterate_add_apply, hmul (N / p) m hm]
  exact hnopal (m + Δ * (N / p)) (by omega) (N % p) (Nat.mod_lt N hp)

theorem buildTemplateSegs_semiWF {b : ℕ} :
    ∀ (k : ℕ) (blocks : Fin (k + 1) → List ℕ) (runDigit slope : Fin k → ℕ) (offset : Fin k → ℤ),
      (∀ i, ∀ d ∈ blocks i, d < b) →
      (∀ j, runDigit j < b) →
      (∀ j, 1 ≤ slope j) →
      ∀ s ∈ buildTemplateSegs k blocks runDigit slope offset, s.SemiWF b
  | 0, blocks, _, _, _, hblk, _, _, s, hs =>
    blockToSegs_semiWF (hblk 0) s hs
  | k + 1, blocks, runDigit, slope, offset, hblk, hrd, hsl, s, hs => by
    simp only [buildTemplateSegs, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs0 | rfl) | hrest
    · exact blockToSegs_semiWF (hblk 0) s hs0
    · exact ⟨hrd 0, Or.inl (hsl 0)⟩
    · exact buildTemplateSegs_semiWF k _ _ _ _
        (fun i => hblk i.succ) (fun j => hrd j.succ) (fun j => hsl j.succ) s hrest

theorem buildTemplateSegs_totalSlope :
    ∀ (k : ℕ) (blocks : Fin (k + 1) → List ℕ) (runDigit slope : Fin k → ℕ) (offset : Fin k → ℤ),
      totalSlope (buildTemplateSegs k blocks runDigit slope offset) = ∑ j : Fin k, slope j
  | 0, blocks, _, _, _ => by simp [buildTemplateSegs, totalSlope_blockToSegs]
  | k + 1, blocks, runDigit, slope, offset => by
    simp [buildTemplateSegs, totalSlope_append, totalSlope_blockToSegs, totalSlope,
      buildTemplateSegs_totalSlope k, Fin.sum_univ_succ]

theorem buildTemplateSegs_firstGrow :
    ∀ (k : ℕ) (hk : 1 ≤ k) (blocks : Fin (k + 1) → List ℕ)
      (runDigit slope : Fin k → ℕ) (offset : Fin k → ℤ),
      (∀ j, 1 ≤ slope j) →
      firstGrow (buildTemplateSegs k blocks runDigit slope offset) =
        some (runDigit ⟨0, by omega⟩)
  | 0, hk, _, _, _, _, _ => by omega
  | k + 1, _, blocks, runDigit, slope, offset, hsl => by
    have h0 : 0 < slope 0 := hsl 0
    simp only [buildTemplateSegs, firstGrow_eq_slopeProfile_head?, slopeProfile_append,
      slopeProfile_blockToSegs, List.nil_append, slopeProfile]
    obtain ⟨c, hc⟩ : ∃ c, slope 0 = c + 1 := ⟨slope 0 - 1, by omega⟩
    simp [hc, List.replicate_succ]

theorem buildTemplateSegs_lastGrow :
    ∀ (k : ℕ) (hk : 1 ≤ k) (blocks : Fin (k + 1) → List ℕ)
      (runDigit slope : Fin k → ℕ) (offset : Fin k → ℤ),
      (∀ j, 1 ≤ slope j) →
      lastGrow (buildTemplateSegs k blocks runDigit slope offset) =
        some (runDigit ⟨k - 1, by omega⟩)
  | 0, hk, _, _, _, _, _ => by omega
  | 1, _, blocks, runDigit, slope, offset, hsl => by
    have h0 : 0 < slope 0 := hsl 0
    obtain ⟨c, hc⟩ : ∃ c, slope 0 = c + 1 := ⟨slope 0 - 1, by omega⟩
    simp [buildTemplateSegs, lastGrow_eq_slopeProfile_getLast?, slopeProfile_append,
      slopeProfile_blockToSegs, slopeProfile, hc, List.replicate_succ']
  | k + 2, _, blocks, runDigit, slope, offset, hsl => by
    have ih := buildTemplateSegs_lastGrow (k + 1) (by omega)
      (fun i => blocks i.succ) (fun j => runDigit j.succ) (fun j => slope j.succ)
      (fun j => offset j.succ) (fun j => hsl j.succ)
    rw [lastGrow_eq_slopeProfile_getLast?] at ih ⊢
    let tailSegs := buildTemplateSegs (k + 1) (fun i => blocks i.succ)
      (fun j => runDigit j.succ) (fun j => slope j.succ) (fun j => offset j.succ)
    have hbuild : buildTemplateSegs (k + 2) blocks runDigit slope offset =
        blockToSegs (blocks 0) ++ [⟨runDigit 0, slope 0, offset 0⟩] ++ tailSegs := rfl
    rw [hbuild, slopeProfile_append, slopeProfile_append, slopeProfile_blockToSegs,
      List.nil_append]
    have hne : slopeProfile tailSegs ≠ [] := by
      intro hempty
      dsimp [tailSegs] at hempty
      rw [hempty] at ih
      simp at ih
    rw [List.getLast?_append_of_ne_nil _ hne]
    exact ih

theorem KRunTemplate.Valid.rawSegs_semiWF {T : KRunTemplate} (hV : T.Valid) :
    ∀ s ∈ T.toRawSegs, s.SemiWF T.b :=
  buildTemplateSegs_semiWF T.k T.blocks T.runDigit T.slope T.offset
    hV.2.2.1 hV.2.2.2.1 hV.2.2.2.2.1

theorem KRunTemplate.Valid.canonSegs_canonical {T : KRunTemplate} (hV : T.Valid) :
    IsCanonicalWord T.b T.canonSegs :=
  coalesceSegs_canonical hV.rawSegs_semiWF

theorem KRunTemplate.Valid.totalSlope_canonSegs {T : KRunTemplate} (hV : T.Valid) :
    totalSlope T.canonSegs = ∑ j : Fin T.k, T.slope j := by
  unfold KRunTemplate.canonSegs
  rw [coalesceSegs_totalSlope hV.rawSegs_semiWF]
  exact buildTemplateSegs_totalSlope T.k T.blocks T.runDigit T.slope T.offset

theorem KRunTemplate.Valid.totalSlope_pos {T : KRunTemplate} (hV : T.Valid) :
    0 < totalSlope T.canonSegs := by
  rw [hV.totalSlope_canonSegs]
  have hk : 1 ≤ T.k := hV.2.1
  have h0 : ⟨0, by omega⟩ ∈ (Finset.univ : Finset (Fin T.k)) := Finset.mem_univ _
  have h1 : 1 ≤ T.slope ⟨0, by omega⟩ := hV.2.2.2.2.1 ⟨0, by omega⟩
  have hle := Finset.single_le_sum (f := T.slope) (fun _ _ => Nat.zero_le _) h0
  omega

/-- Symbolic closure identity: if `T` is valid and closes in `p` steps with parameter shift `Δ`,
then `symWordIter T.b p T.canonSegs = shiftSegs T.canonSegs Δ` segment-for-segment. -/
theorem KRunTemplate.Valid.symWordIter_eq_shiftSegs {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) :
    symWordIter T.b p T.canonSegs = shiftSegs T.canonSegs Δ := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hit := symWordIter_spec hb p hcan0
  rcases hit.2.2.2.2 with ⟨M₁, hM₁⟩
  apply canonicalWord_unique hit.1 (shiftSegs_canonical hcan0 Δ)
  refine ⟨max T.m0 (max M₁ (wordThresh T.toRawSegs)), fun m hm => ?_⟩
  simp only [max_le_iff] at hm
  have hm_raw : wordThresh T.toRawSegs ≤ m := hm.2.2
  have hm_raw_d : wordThresh T.toRawSegs ≤ m + Δ := by omega
  have hev0 : evalSegs T.canonSegs m = T.evalWord m :=
    (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
  have hev_d : evalSegs T.canonSegs (m + Δ) = T.evalWord (m + Δ) :=
    (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw_d).2
  rw [(hM₁ m hm.2.1).1, hev0, evalSegs_shiftSegs, hev_d]
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm.1
  have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) :=
    hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
  apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m p) hval_d
  rw [← revAddStep_iterate_ofDigitsMSB hb hval_m p]
  exact hCl.2.2 m hm.1

/-- Canonical step-`t` overflow bit `λ_t ∈ {0, 1}` of a valid `KRunTemplate`. -/
def KRunTemplate.overflowBit (T : KRunTemplate) (t : ℕ) : ℕ :=
  symOverflowAt T.b t T.canonSegs

/-- **Lemma 2.1 (`global_growth_identity`, `m1-report.md` eq. (1))**: for EVERY valid closed
`k`-run periodic template `T` (`p ≥ 1`, `Δ ≥ 1`, arbitrary positive slopes, arbitrary block widths),
the step overflows `λ_t ∈ {0, 1}` stabilize for large `m` and sum to
`∑_{t=0}^{p-1} λ_t = (∑_{j=1}^k c_j) * Δ ≥ k * Δ ≥ 1`. -/
theorem global_growth_identity {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) :
    (∀ t < p, T.overflowBit t ≤ 1) ∧
    (∑ t ∈ Finset.range p, T.overflowBit t = (∑ j : Fin T.k, T.slope j) * Δ) ∧
    T.k * Δ ≤ ∑ t ∈ Finset.range p, T.overflowBit t ∧
    (∃ M : ℕ, ∀ m ≥ M, ∀ t < p,
      stepOverflow T.b ((revAddWord T.b)^[t] (T.evalWord m)) = T.overflowBit t) := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hit := symWordIter_spec hb p hcan0
  have heq := hV.symWordIter_eq_shiftSegs hCl
  have hconst_eq : totalConst (symWordIter T.b p T.canonSegs) =
      totalConst (shiftSegs T.canonSegs Δ) := congrArg totalConst heq
  rw [hit.2.2.1, totalConst_shiftSegs, hV.totalSlope_canonSegs] at hconst_eq
  have hsum_int : ∑ t ∈ Finset.range p, (T.overflowBit t : ℤ) =
      ((∑ j : Fin T.k, T.slope j : ℕ) : ℤ) * (Δ : ℤ) := by
    unfold KRunTemplate.overflowBit
    linarith
  have hsum_nat : ∑ t ∈ Finset.range p, T.overflowBit t = (∑ j : Fin T.k, T.slope j) * Δ := by
    have hcast : ((∑ t ∈ Finset.range p, T.overflowBit t : ℕ) : ℤ) =
        (((∑ j : Fin T.k, T.slope j) * Δ : ℕ) : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using hsum_int
    exact Int.ofNat.inj hcast
  have hov_le : ∀ t < p, T.overflowBit t ≤ 1 := by
    intro t _
    have hct := (symWordIter_spec hb t hcan0).1
    exact (symRevAddStep_spec hb hct.1).2.1
  have hslope_ge_k : T.k ≤ ∑ j : Fin T.k, T.slope j := by
    calc
      T.k = ∑ _j : Fin T.k, 1 := by simp
      _ ≤ ∑ j : Fin T.k, T.slope j := Finset.sum_le_sum (fun j _ => hV.2.2.2.2.1 j)
  rcases hit.2.2.2.2 with ⟨M₁, hM₁⟩
  refine ⟨hov_le, hsum_nat, ?_, max M₁ (wordThresh T.toRawSegs), ?_⟩
  · rw [hsum_nat]
    exact Nat.mul_le_mul_right Δ hslope_ge_k
  · intro m hm t ht
    simp only [max_le_iff] at hm
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm.2).2
    rw [← hev]
    exact ((hM₁ m hm.1).2 t ht).symm

/-- Abstract Even-Base Pair Orbit Dichotomy: core induction for Theorem 1 (both Parts 1 and 2). -/
theorem even_base_pair_orbit_dichotomy {b p : ℕ} (hb : 2 ≤ b) (heven : Even b) (hp : 1 ≤ p)
    {u v : ℕ → ℕ}
    (_hlt : ∀ t ≤ p, u t < b ∧ v t < b)
    (hstep : ∀ t < p, ∃ c₁ ≤ 1, ∃ c₂ ≤ 1,
      u (t + 1) = steadyPairDigit b (v t) (u t) c₁ ∧
      v (t + 1) = steadyPairDigit b (u t) (v t) c₂)
    (hper : u p = u 0 ∧ v p = v 0) :
    ((∀ t ≤ p, (u t = 0 ∧ v t = b - 1) ∨ (u t = b - 1 ∧ v t = 0)) ∧
      ¬ (u 0 = v 0)) ∨
    (u 0 = v 0 ∧ (symDigitMap b)^[p] (u 0) = u 0 ∧
      ∀ t ≤ p, u t = (symDigitMap b)^[t] (u 0) ∧
        v t = (symDigitMap b)^[t] (u 0) ∧ 2 * u t ≠ b - 1) := by
  rcases heven with ⟨halfB, hhalf⟩
  have h2_ne_b1 : ∀ d : ℕ, 2 * d ≠ b - 1 := by omega
  have hnonprop_eq : ∀ t < p, u t + v t ≠ b - 1 → u (t + 1) = v (t + 1) := by
    intro t ht hne
    rcases hstep t ht with ⟨c₁, _, c₂, _, hu1, hv1⟩
    rw [hu1, hv1, steadyPairDigit_comm]
    unfold steadyPairDigit
    simp [hne]
  have hsym_tail : ∀ t₀ s : ℕ, t₀ + s ≤ p → u t₀ = v t₀ →
      u (t₀ + s) = (symDigitMap b)^[s] (u t₀) ∧
      v (t₀ + s) = (symDigitMap b)^[s] (u t₀) ∧
      2 * u (t₀ + s) ≠ b - 1 := by
    intro t₀ s
    induction s with
    | zero =>
      intro _ heq0
      exact ⟨rfl, heq0.symm, h2_ne_b1 (u t₀)⟩
    | succ s ih =>
      intro hle heq0
      have ih' := ih (by omega) heq0
      rcases hstep (t₀ + s) (by omega) with ⟨c₁, _, c₂, _, hu1, hv1⟩
      have heq_s : v (t₀ + s) = u (t₀ + s) := ih'.2.1.trans ih'.1.symm
      rw [heq_s, steadyPairDigit_self_eq_symDigitMap ih'.2.2, ih'.1,
        ← Function.iterate_succ_apply' (symDigitMap b) s (u t₀)] at hu1
      rw [heq_s, steadyPairDigit_self_eq_symDigitMap ih'.2.2, ih'.1,
        ← Function.iterate_succ_apply' (symDigitMap b) s (u t₀)] at hv1
      have hadd : t₀ + (s + 1) = t₀ + s + 1 := by omega
      rw [hadd]
      exact ⟨hu1, hv1, h2_ne_b1 _⟩
  by_cases hbreak : ∃ t < p, u t + v t ≠ b - 1 ∨ u (t + 1) = v (t + 1)
  · right
    rcases hbreak with ⟨t₀, ht₀, hcond⟩
    have heq1 : u (t₀ + 1) = v (t₀ + 1) := by
      rcases hcond with hne | heq
      · exact hnonprop_eq t₀ ht₀ hne
      · exact heq
    have h_at_p := hsym_tail (t₀ + 1) (p - (t₀ + 1)) (by omega) heq1
    have hp_eq : t₀ + 1 + (p - (t₀ + 1)) = p := by omega
    rw [hp_eq] at h_at_p
    have hu0v0 : u 0 = v 0 := by
      rw [← hper.1, ← hper.2, h_at_p.1, h_at_p.2.1]
    have hall : ∀ t ≤ p, u t = (symDigitMap b)^[t] (u 0) ∧
        v t = (symDigitMap b)^[t] (u 0) ∧ 2 * u t ≠ b - 1 := by
      intro t ht
      simpa using hsym_tail 0 t (by omega) hu0v0
    have hfp : (symDigitMap b)^[p] (u 0) = u 0 := by
      have hp' := (hall p (le_refl p)).1
      omega
    exact ⟨hu0v0, hfp, hall⟩
  · left
    push Not at hbreak
    have hsucc_prop : ∀ t < p,
        (u (t + 1) = 0 ∧ v (t + 1) = b - 1) ∨ (u (t + 1) = b - 1 ∧ v (t + 1) = 0) := by
      intro t ht
      have hb_t := hbreak t ht
      rcases hstep t ht with ⟨c₁, hc₁, c₂, hc₂, hu1, hv1⟩
      have hsum_comm : v t + u t = b - 1 := by omega
      simp only [steadyPairDigit, hb_t.1, hsum_comm, ↓reduceIte] at hu1 hv1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc₁ with rfl | rfl <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc₂ with rfl | rfl
      · exfalso; apply hb_t.2; omega
      · right; exact ⟨by omega, by omega⟩
      · left; exact ⟨by omega, by omega⟩
      · exfalso; apply hb_t.2; omega
    have hall_prop : ∀ t ≤ p,
        (u t = 0 ∧ v t = b - 1) ∨ (u t = b - 1 ∧ v t = 0) := by
      intro t ht
      cases t with
      | zero =>
        have hp_prop := hsucc_prop (p - 1) (by omega)
        have hp_sub : p - 1 + 1 = p := by omega
        rw [hp_sub, hper.1, hper.2] at hp_prop
        exact hp_prop
      | succ t' => exact hsucc_prop t' (by omega)
    refine ⟨hall_prop, ?_⟩
    have h0 := hall_prop 0 (by omega)
    rcases h0 with ⟨hu0, hv0⟩ | ⟨hu0, hv0⟩ <;> omega

theorem forall₂_zip_getElem {b : ℕ} {L L' : List ℕ}
    (hf : List.Forall₂ (fun pair outDig => ∃ cIn ≤ 1, outDig = steadyPairDigit b pair.1 pair.2 cIn)
      (List.zip L L.reverse) L') :
    L'.length = L.length ∧
    ∀ (idx : ℕ) (hidx : idx < L.length),
      ∃ cIn ≤ 1,
        L'[idx]'(by have h := hf.length_eq; simp at h; omega) =
          steadyPairDigit b (L[L.length - 1 - idx]'(by omega)) (L[idx]'hidx) cIn := by
  have hlen : L'.length = L.length := by
    have h := hf.length_eq
    simp at h
    omega
  refine ⟨hlen, fun idx hidx => ?_⟩
  have hrel := (List.forall₂_iff_get.mp hf).2 idx (by simp [hidx]) (by omega)
  simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_reverse] at hrel
  rcases hrel with ⟨cIn, hc, heq⟩
  exact ⟨cIn, hc, by rw [heq, steadyPairDigit_comm]⟩

/-- MSD-nearest (`u_t`) and LSD-nearest (`v_t`) canonical positive-slope run digits of `T` at
phase `t`. -/
def KRunTemplate.outerFirstDigit (T : KRunTemplate) (t : ℕ) : ℕ :=
  (firstGrow (symWordIter T.b t T.canonSegs)).getD 0

def KRunTemplate.outerLastDigit (T : KRunTemplate) (t : ℕ) : ℕ :=
  (lastGrow (symWordIter T.b t T.canonSegs)).getD 0

theorem KRunTemplate.Valid.outerDigits_zero {T : KRunTemplate} (hV : T.Valid) :
    T.outerFirstDigit 0 = T.runDigit ⟨0, hV.2.1⟩ ∧
    T.outerLastDigit 0 = T.runDigit ⟨T.k - 1, by have := hV.2.1; omega⟩ := by
  unfold KRunTemplate.outerFirstDigit KRunTemplate.outerLastDigit symWordIter KRunTemplate.canonSegs
  rw [firstGrow_eq_slopeProfile_head?, lastGrow_eq_slopeProfile_getLast?,
    slopeProfile_coalesceSegs, ← firstGrow_eq_slopeProfile_head?,
    ← lastGrow_eq_slopeProfile_getLast?]
  unfold KRunTemplate.toRawSegs
  rw [buildTemplateSegs_firstGrow T.k hV.2.1 T.blocks T.runDigit T.slope T.offset hV.2.2.2.2.1,
    buildTemplateSegs_lastGrow T.k hV.2.1 T.blocks T.runDigit T.slope T.offset hV.2.2.2.2.1]
  simp

/-- **Theorem 1 Part 1 (`even_base_band_rigidity`, `m1-report.md` §2) — 100% UNCONDITIONAL**:
In EVERY even base `b ≥ 2` and at EVERY period `p ≥ 1`, for ANY valid closed `k`-run (`k ≥ 1`)
periodic template `T` (including arbitrary non-palindromic slope vectors `(c_1, ..., c_k)` and
arbitrary boundary/junction/center widths `|A_0|, ..., |A_k|`), the outermost growing run pair
`(u_t, v_t)` is locked across ALL phases `0 ≤ t ≤ p` to exclusively EITHER:
1. **`OUTER_PROP`**: `{u_t, v_t} = {0, b - 1}` for all `0 ≤ t ≤ p`, OR
2. **`OUTER_SYM`**: `u_t = v_t = f_b^[t](d_0)` with `f_b^[p](d_0) = d_0` and `2 * u_t ≠ b - 1`
   for all `0 ≤ t ≤ p`. -/
theorem even_base_band_rigidity {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b) :
    let u := T.outerFirstDigit
    let v := T.outerLastDigit
    (u p = u 0 ∧ v p = v 0) ∧
    (((∀ t ≤ p, (u t = 0 ∧ v t = T.b - 1) ∨ (u t = T.b - 1 ∧ v t = 0)) ∧ u 0 ≠ v 0) ∨
     (∃ d0 < T.b, (symDigitMap T.b)^[p] d0 = d0 ∧
       ∀ t ≤ p, u t = (symDigitMap T.b)^[t] d0 ∧
         v t = (symDigitMap T.b)^[t] d0 ∧ 2 * u t ≠ T.b - 1)) := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hCpos : 0 < (slopeProfile T.canonSegs).length := by
    rw [slopeProfile_length]
    exact hV.totalSlope_pos
  let C := (slopeProfile T.canonSegs).length
  have hlen_t : ∀ t, (slopeProfile (symWordIter T.b t T.canonSegs)).length = C :=
    fun t => (symWordIter_spec hb t hcan0).2.2.2.1
  have hu_eq : ∀ t, T.outerFirstDigit t =
      (slopeProfile (symWordIter T.b t T.canonSegs))[0]'(by rw [hlen_t]; exact hCpos) := by
    intro t
    unfold KRunTemplate.outerFirstDigit
    rw [firstGrow_eq_slopeProfile_head?]
    exact head?_getD_eq_getElem_zero _ _
  have hv_eq : ∀ t, T.outerLastDigit t =
      (slopeProfile (symWordIter T.b t T.canonSegs))[C - 1]'(by rw [hlen_t]; omega) := by
    intro t
    unfold KRunTemplate.outerLastDigit
    rw [lastGrow_eq_slopeProfile_getLast?]
    have hne : slopeProfile (symWordIter T.b t T.canonSegs) ≠ [] := by
      intro hnil
      have := hlen_t t
      rw [hnil] at this
      simp at this
      omega
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem]
    congr 1
    rw [hlen_t]
  have hprof_lt : ∀ t (idx : ℕ) (hidx : idx < C),
      (slopeProfile (symWordIter T.b t T.canonSegs))[idx]'(by rw [hlen_t]; exact hidx) < T.b := by
    intro t idx hidx
    have hct := (symWordIter_spec hb t hcan0).1
    have hmem : (slopeProfile (symWordIter T.b t T.canonSegs))[idx]'(by rw [hlen_t]; exact hidx) ∈
        slopeProfile (symWordIter T.b t T.canonSegs) := List.getElem_mem _
    have haux : ∀ (L : List Seg), (∀ s ∈ L, s.WellFormed T.b) →
        ∀ d ∈ slopeProfile L, d < T.b := by
      intro L hL d hd
      induction L with
      | nil => simp [slopeProfile] at hd
      | cons s ss ih =>
        simp only [slopeProfile, List.mem_append, List.mem_replicate] at hd
        rcases hd with ⟨_, rfl⟩ | hd'
        · exact (hL s (List.mem_cons_self ..)).1
        · exact ih (fun x hx => hL x (List.mem_cons_of_mem s hx)) hd'
    exact haux _ hct.1 _ hmem
  have hstep_uv : ∀ t < p, ∃ c₁ ≤ 1, ∃ c₂ ≤ 1,
      T.outerFirstDigit (t + 1) = steadyPairDigit T.b (T.outerLastDigit t) (T.outerFirstDigit t) c₁ ∧
      T.outerLastDigit (t + 1) = steadyPairDigit T.b (T.outerFirstDigit t) (T.outerLastDigit t) c₂ := by
    intro t _
    have hct := (symWordIter_spec hb t hcan0).1
    have hf2 := (symRevAddStep_spec hb hct.1).2.2.2.2.1
    have hget := forall₂_zip_getElem hf2
    rcases hget.2 0 (by rw [hlen_t]; exact hCpos) with ⟨c₁, hc₁, heq₁⟩
    rcases hget.2 (C - 1) (by rw [hlen_t]; omega) with ⟨c₂, hc₂, heq₂⟩
    refine ⟨c₁, hc₁, c₂, hc₂, ?_, ?_⟩
    · rw [hu_eq (t + 1), hv_eq t, hu_eq t]
      simp only [symWordIter_succ]
      convert heq₁ using 2
      congr 1
      rw [hlen_t]; omega
    · rw [hv_eq (t + 1), hu_eq t, hv_eq t]
      simp only [symWordIter_succ]
      convert heq₂ using 2
      congr 1
      rw [hlen_t]; omega
  have hper_prof : slopeProfile (symWordIter T.b p T.canonSegs) = slopeProfile T.canonSegs := by
    rw [hV.symWordIter_eq_shiftSegs hCl, slopeProfile_shiftSegs]
  have hper_uv : T.outerFirstDigit p = T.outerFirstDigit 0 ∧
      T.outerLastDigit p = T.outerLastDigit 0 := by
    simp [KRunTemplate.outerFirstDigit, KRunTemplate.outerLastDigit, symWordIter,
      firstGrow_eq_slopeProfile_head?, lastGrow_eq_slopeProfile_getLast?, hper_prof]
  refine ⟨hper_uv, ?_⟩
  have hdich := even_base_pair_orbit_dichotomy hb heven hCl.1
    (fun t _ => ⟨hu_eq t ▸ hprof_lt t 0 hCpos, hv_eq t ▸ hprof_lt t (C - 1) (by omega)⟩)
    hstep_uv hper_uv
  rcases hdich with hprop | hsym
  · exact Or.inl hprop
  · exact Or.inr ⟨T.outerFirstDigit 0, hu_eq 0 ▸ hprof_lt 0 0 hCpos, hsym.2.1, hsym.2.2⟩

/-- Immediate Base-10 corollary of Theorem 1: NO valid closed base-10 `k`-run template (`k ≥ 1`,
any period `p ≥ 1`, any positive slopes, any widths) can have non-extremal `PROP` outer run digits
`(1, 8), (2, 7), (3, 6), (4, 5)` (or their reversals). -/
theorem base10_non_extremal_prop_impossible {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ) :
    let u0 := T.runDigit ⟨0, hV.2.1⟩
    let v0 := T.runDigit ⟨T.k - 1, by have := hV.2.1; omega⟩
    u0 + v0 = 9 → (u0 = 0 ∧ v0 = 9) ∨ (u0 = 9 ∧ v0 = 0) := by
  intro u0 v0 hsum
  have heven : Even T.b := by rw [hb10]; exact ⟨5, rfl⟩
  have hrig := (even_base_band_rigidity hV hCl heven).2
  have hz := hV.outerDigits_zero
  rcases hrig with ⟨hprop, _⟩ | ⟨d0, _, _, hall⟩
  · have h0 := hprop 0 (by omega)
    have hb9 : T.b - 1 = 9 := by omega
    rw [hz.1, hz.2, hb9] at h0
    exact h0
  · exfalso
    have h0 := hall 0 (by omega)
    rw [hz.1, hz.2] at h0
    have heq : u0 = v0 := h0.1.trans h0.2.1.symm
    omega

/-- Unit-slope mirror-band dichotomy (`palindromic_slope_band_rigidity` / general slope-unit form
of Theorem 1 Part 2): for EVERY slope coordinate `idx < C_tot`, the facing pair
`(P_t[idx], P_t[C_tot - 1 - idx])` across `0 ≤ t ≤ p` is locked to either `{0, b - 1}` `PROP` or
periodic symmetric `symDigitMap b`. In particular, for palindromic slopes `c_j = c_{k+1-j}`, every
paired interior band `(d_{j,0}, d_{k+1-j,0})` obeys the exact `PROP` vs `SYM` dichotomy! -/
theorem all_slope_band_rigidity {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b)
    (idx : ℕ) (hidx : idx < (slopeProfile T.canonSegs).length) :
    let C := (slopeProfile T.canonSegs).length
    let hlen : ∀ t, (slopeProfile (symWordIter T.b t T.canonSegs)).length = C :=
      fun t => (symWordIter_spec hV.1 t hV.canonSegs_canonical).2.2.2.1
    let u := fun t => (slopeProfile (symWordIter T.b t T.canonSegs))[idx]'(by rw [hlen]; exact hidx)
    let v := fun t => (slopeProfile (symWordIter T.b t T.canonSegs))[C - 1 - idx]'(by rw [hlen]; omega)
    (((∀ t ≤ p, (u t = 0 ∧ v t = T.b - 1) ∨ (u t = T.b - 1 ∧ v t = 0)) ∧ u 0 ≠ v 0) ∨
     (∃ d0 < T.b, (symDigitMap T.b)^[p] d0 = d0 ∧
       ∀ t ≤ p, u t = (symDigitMap T.b)^[t] d0 ∧
         v t = (symDigitMap T.b)^[t] d0 ∧ 2 * u t ≠ T.b - 1)) := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  let C := (slopeProfile T.canonSegs).length
  have hlen : ∀ t, (slopeProfile (symWordIter T.b t T.canonSegs)).length = C :=
    fun t => (symWordIter_spec hb t hcan0).2.2.2.1
  let u := fun t => (slopeProfile (symWordIter T.b t T.canonSegs))[idx]'(by rw [hlen]; exact hidx)
  let v := fun t => (slopeProfile (symWordIter T.b t T.canonSegs))[C - 1 - idx]'(by rw [hlen]; omega)
  have hprof_lt : ∀ t (q : ℕ) (hq : q < C),
      (slopeProfile (symWordIter T.b t T.canonSegs))[q]'(by rw [hlen]; exact hq) < T.b := by
    intro t q hq
    have hct := (symWordIter_spec hb t hcan0).1
    have hmem := List.getElem_mem (l := slopeProfile (symWordIter T.b t T.canonSegs))
      (n := q) (by rw [hlen]; exact hq)
    have haux : ∀ (L : List Seg), (∀ s ∈ L, s.WellFormed T.b) →
        ∀ d ∈ slopeProfile L, d < T.b := by
      intro L hL d hd
      induction L with
      | nil => simp [slopeProfile] at hd
      | cons s ss ih =>
        simp only [slopeProfile, List.mem_append, List.mem_replicate] at hd
        rcases hd with ⟨_, rfl⟩ | hd'
        · exact (hL s (List.mem_cons_self ..)).1
        · exact ih (fun x hx => hL x (List.mem_cons_of_mem s hx)) hd'
    exact haux _ hct.1 _ hmem
  have hstep_uv : ∀ t < p, ∃ c₁ ≤ 1, ∃ c₂ ≤ 1,
      u (t + 1) = steadyPairDigit T.b (v t) (u t) c₁ ∧
      v (t + 1) = steadyPairDigit T.b (u t) (v t) c₂ := by
    intro t _
    have hct := (symWordIter_spec hb t hcan0).1
    have hf2 := (symRevAddStep_spec hb hct.1).2.2.2.2.1
    have hget := forall₂_zip_getElem hf2
    rcases hget.2 idx (by rw [hlen]; exact hidx) with ⟨c₁, hc₁, heq₁⟩
    rcases hget.2 (C - 1 - idx) (by rw [hlen]; omega) with ⟨c₂, hc₂, heq₂⟩
    refine ⟨c₁, hc₁, c₂, hc₂, ?_, ?_⟩
    · dsimp only [u, v]
      simp only [symWordIter_succ]
      convert heq₁ using 2
      congr 1; rw [hlen]
    · dsimp only [u, v]
      simp only [symWordIter_succ]
      convert heq₂ using 2
      congr 1; rw [hlen]; omega
  have hper_prof : slopeProfile (symWordIter T.b p T.canonSegs) = slopeProfile T.canonSegs := by
    rw [hV.symWordIter_eq_shiftSegs hCl, slopeProfile_shiftSegs]
  have hper_uv : u p = u 0 ∧ v p = v 0 := by
    dsimp only [u, v, symWordIter]
    simp only [hper_prof]
    exact ⟨rfl, rfl⟩
  have hdich := even_base_pair_orbit_dichotomy hb heven hCl.1
    (fun t _ => ⟨hprof_lt t idx hidx, hprof_lt t (C - 1 - idx) (by omega)⟩)
    hstep_uv hper_uv
  rcases hdich with hprop | hsym
  · exact Or.inl hprop
  · exact Or.inr ⟨u 0, hprof_lt 0 idx hidx, hsym.2.1, hsym.2.2⟩

theorem buildTemplateSegs_slopeProfile_getElem :
    ∀ (k : ℕ) (blocks : Fin (k + 1) → List ℕ) (runDigit slope : Fin k → ℕ) (offset : Fin k → ℤ)
      (j : Fin k),
      (∀ i, 1 ≤ slope i) →
      let Cprev := ∑ i ∈ Finset.univ.filter (· < j), slope i
      ∃ hlt : Cprev < (slopeProfile (buildTemplateSegs k blocks runDigit slope offset)).length,
        (slopeProfile (buildTemplateSegs k blocks runDigit slope offset))[Cprev]'hlt = runDigit j
  | 0, _, _, _, _, j, _ => Fin.elim0 j
  | k + 1, blocks, runDigit, slope, offset, j, hsl => by
    refine Fin.cases ?_ ?_ j
    · have h0 : 0 < slope 0 := hsl 0
      obtain ⟨c, hc⟩ : ∃ c, slope 0 = c + 1 := ⟨slope 0 - 1, by omega⟩
      have hfilt : (Finset.univ.filter (· < (0 : Fin (k + 1)))) = ∅ := by
        ext x; simp
      dsimp only
      rw [hfilt, Finset.sum_empty]
      simp [buildTemplateSegs, slopeProfile_append, slopeProfile_blockToSegs, slopeProfile,
        hc, List.replicate_succ]
    · intro j'
      have ih := buildTemplateSegs_slopeProfile_getElem k
        (fun i => blocks i.succ) (fun i => runDigit i.succ) (fun i => slope i.succ)
        (fun i => offset i.succ) j' (fun i => hsl i.succ)
      have hsum_eq : (∑ i ∈ Finset.univ.filter (· < j'.succ), slope i) =
          slope 0 + ∑ i ∈ Finset.univ.filter (· < j'), slope i.succ := by
        rw [Finset.sum_filter, Fin.sum_univ_succ]
        have h0lt : (0 : Fin (k + 1)) < j'.succ := show (0 : ℕ) < j'.1 + 1 by omega
        simp only [Fin.succ_lt_succ_iff, Finset.sum_filter, h0lt, ↓reduceIte]
      dsimp only at ih ⊢
      rcases ih with ⟨hlt', heq'⟩
      rw [hsum_eq]
      simp only [buildTemplateSegs, slopeProfile_append, slopeProfile_blockToSegs,
        List.nil_append, slopeProfile]
      have hlen0 : (List.replicate (slope 0) (runDigit 0)).length = slope 0 := List.length_replicate
      refine ⟨by simp [hlt'], ?_⟩
      rw [List.getElem_append_right (by simp)]
      simpa [hlen0] using heq'

theorem getElem_of_eq {xs ys : List ℕ} {i : ℕ} {hx : i < xs.length} {hy : i < ys.length}
    (heq : xs = ys) : xs[i]'hx = ys[i]'hy := by
  subst heq
  rfl

theorem getElem_of_idx_eq {xs : List ℕ} {i k : ℕ} {hi : i < xs.length} {hk : k < xs.length}
    (heq : i = k) : xs[i]'hi = xs[k]'hk := by
  subst heq
  rfl

/-- **Theorem 1 Part 2 (`palindromic_slope_band_rigidity`, `m1-report.md` §2)**:
When the slope vector is palindromic (`c_j = c_{k + 1 - j}`, i.e. `T.slope j = T.slope j.rev`),
every initial paired run `(T.runDigit j, T.runDigit j.rev)` (`j : Fin T.k`) is locked to either
extremal `{0, b - 1}` `PROP` (requiring `j ≠ j.rev`, so the central run when `k` is odd can never
be `PROP`!) or periodic symmetric `(symDigitMap b)^[p] d_0 = d_0` with `2 * d_0 ≠ b - 1`. -/
theorem palindromic_slope_band_rigidity {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b)
    (hpal : ∀ i : Fin T.k, T.slope i = T.slope i.rev) (j : Fin T.k) :
    ((T.runDigit j = 0 ∧ T.runDigit j.rev = T.b - 1) ∨
      (T.runDigit j = T.b - 1 ∧ T.runDigit j.rev = 0)) ∨
    (T.runDigit j = T.runDigit j.rev ∧
      (symDigitMap T.b)^[p] (T.runDigit j) = T.runDigit j ∧
      2 * T.runDigit j ≠ T.b - 1) := by
  let idx := ∑ i ∈ Finset.univ.filter (· < j), T.slope i
  have hget_j := buildTemplateSegs_slopeProfile_getElem T.k T.blocks T.runDigit T.slope T.offset
    j hV.2.2.2.2.1
  rcases hget_j with ⟨hlt_raw, heq_j⟩
  have hprof_eq : slopeProfile T.canonSegs = slopeProfile T.toRawSegs :=
    slopeProfile_coalesceSegs T.toRawSegs
  have hidx_lt : idx < (slopeProfile T.canonSegs).length := by
    rw [hprof_eq]; exact hlt_raw
  -- Mirror index C - 1 - idx lies inside band j.rev!
  -- Specifically, C = sum_{i < j} slope i + slope j + sum_{j < i} slope i, and by hpal,
  -- sum_{j < i} slope i = sum_{i < j.rev} slope i!
  have hsum_gt : (∑ i ∈ Finset.univ.filter (j < ·), T.slope i) =
      ∑ i ∈ Finset.univ.filter (· < j.rev), T.slope i := by
    apply Finset.sum_bij (fun i _ => i.rev)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Fin.rev_lt_rev.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.rev_injective h
    · intro i hi
      refine ⟨i.rev, ?_, Fin.rev_rev i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hi
    · intro i _; exact hpal i
  have htot_split : (slopeProfile T.toRawSegs).length =
      idx + T.slope j + ∑ i ∈ Finset.univ.filter (· < j.rev), T.slope i := by
    unfold KRunTemplate.toRawSegs
    rw [slopeProfile_length, buildTemplateSegs_totalSlope, ← hsum_gt]
    have hpart : (Finset.univ : Finset (Fin T.k)) =
        Finset.univ.filter (· < j) ∪ ({j} ∪ Finset.univ.filter (j < ·)) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy x j with h1 | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h2)
    conv_lhs => rw [hpart]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton, ← Nat.add_assoc]
    · simp only [Finset.disjoint_singleton_left, Finset.mem_filter, lt_irrefl, and_false,
        not_false_eq_true]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | hx2' <;> omega
  -- Evaluate (slopeProfile T.toRawSegs)[C - 1 - idx] inside the replicate (slope j.rev) block!
  have hrev_val : ∀ (k : ℕ) (blocks : Fin (k + 1) → List ℕ) (runDigit slope : Fin k → ℕ)
      (offset : Fin k → ℤ) (r : Fin k) (off : ℕ),
      off < slope r →
      let pos := (∑ i ∈ Finset.univ.filter (· < r), slope i) + off
      ∃ hlt : pos < (slopeProfile (buildTemplateSegs k blocks runDigit slope offset)).length,
        (slopeProfile (buildTemplateSegs k blocks runDigit slope offset))[pos]'hlt = runDigit r := by
    intro k
    induction k with
    | zero => intro _ _ _ _ r; exact Fin.elim0 r
    | succ k ih =>
      intro blocks runDigit slope offset r
      refine Fin.cases ?_ ?_ r
      · intro off hoff
        have hfilt : (Finset.univ.filter (· < (0 : Fin (k + 1)))) = ∅ := by ext x; simp
        dsimp only
        rw [hfilt, Finset.sum_empty, Nat.zero_add]
        simp only [buildTemplateSegs, slopeProfile_append, slopeProfile_blockToSegs,
          List.nil_append, List.append_nil, slopeProfile]
        have hoff' : off < (List.replicate (slope 0) (runDigit 0)).length := by simpa using hoff
        refine ⟨by simp; omega, ?_⟩
        rw [List.getElem_append_left hoff', List.getElem_replicate]
      · intro r' off hoff
        have ih' := ih (fun i => blocks i.succ) (fun i => runDigit i.succ)
          (fun i => slope i.succ) (fun i => offset i.succ) r' off hoff
        have hsum_eq : (∑ i ∈ Finset.univ.filter (· < r'.succ), slope i) + off =
            slope 0 + ((∑ i ∈ Finset.univ.filter (· < r'), slope i.succ) + off) := by
          rw [Finset.sum_filter, Fin.sum_univ_succ]
          have h0lt : (0 : Fin (k + 1)) < r'.succ := show (0 : ℕ) < r'.1 + 1 by omega
          simp only [Fin.succ_lt_succ_iff, Finset.sum_filter, h0lt, ↓reduceIte, Nat.add_assoc]
        dsimp only at ih' ⊢
        rcases ih' with ⟨hlt', heq'⟩
        rw [hsum_eq]
        simp only [buildTemplateSegs, slopeProfile_append, slopeProfile_blockToSegs,
          List.nil_append, List.append_nil, slopeProfile]
        refine ⟨by simp [hlt'], ?_⟩
        rw [List.getElem_append_right (by simp)]
        simpa using heq'
  have hj_pos : 1 ≤ T.slope j := hV.2.2.2.2.1 j
  have hoff_lt : T.slope j - 1 < T.slope j.rev := by rw [← hpal j]; omega
  rcases hrev_val T.k T.blocks T.runDigit T.slope T.offset j.rev (T.slope j - 1) hoff_lt with
    ⟨hlt_mir, heq_mir⟩
  have hmir_idx : (slopeProfile T.canonSegs).length - 1 - idx =
      (∑ i ∈ Finset.univ.filter (· < j.rev), T.slope i) + (T.slope j - 1) := by
    rw [hprof_eq, htot_split]; omega
  have hband := all_slope_band_rigidity hV hCl heven idx hidx_lt
  have hlen0 : (slopeProfile (symWordIter T.b 0 T.canonSegs)).length =
      (slopeProfile T.canonSegs).length := rfl
  have hu0_eq : (slopeProfile (symWordIter T.b 0 T.canonSegs))[idx]'(by rw [hlen0]; exact hidx_lt) =
      T.runDigit j := by
    change (slopeProfile T.canonSegs)[idx]'hidx_lt = T.runDigit j
    simp only [hprof_eq]
    exact heq_j
  have hv0_eq : (slopeProfile (symWordIter T.b 0 T.canonSegs))[
      (slopeProfile T.canonSegs).length - 1 - idx]'(by rw [hlen0]; omega) = T.runDigit j.rev := by
    have h1 : (slopeProfile (symWordIter T.b 0 T.canonSegs))[
        (slopeProfile T.canonSegs).length - 1 - idx]'(by rw [hlen0]; omega) =
      (slopeProfile T.toRawSegs)[
        (slopeProfile T.canonSegs).length - 1 - idx]'(by rw [← hprof_eq]; omega) :=
      getElem_of_eq hprof_eq
    rw [h1]
    unfold KRunTemplate.toRawSegs
    exact (getElem_of_idx_eq hmir_idx).trans heq_mir
  rcases hband with ⟨hprop, _⟩ | ⟨d0, _, hfp, hall⟩
  · have h0 := hprop 0 (by omega)
    dsimp only at h0
    rw [hu0_eq, hv0_eq] at h0
    exact Or.inl h0
  · have h0 := hall 0 (by omega)
    dsimp only at h0
    rw [hu0_eq, hv0_eq] at h0
    simp only [Function.iterate_zero, id_eq] at h0
    rw [← h0.1] at hfp
    exact Or.inr ⟨h0.1.trans h0.2.1.symm, hfp, h0.2.2⟩

/-! ## 5. Base-10 Orbit & Shadow `as4` SCC Classification + Universal `(0,0)/(b-1,b-1)` Outer No-Go -/

/-- Exact Base-10 symmetric self-addition orbit partition (`m1-report.md` §2 Note):
- `0` and `9` are fixed points (`FIXED_0`, `FIXED_9`),
- `{3, 6}` is a 2-cycle (`CYCLE2`: `3 ↔ 6`),
- `{1, 2, 4, 8, 7, 5}` is a 6-cycle (`CYCLE6`: `1 → 2 → 4 → 8 → 7 → 5 → 1`). -/
theorem base10_symDigitMap_orbits :
    symDigitMap 10 0 = 0 ∧
    symDigitMap 10 9 = 9 ∧
    symDigitMap 10 3 = 6 ∧ symDigitMap 10 6 = 3 ∧
    symDigitMap 10 1 = 2 ∧ symDigitMap 10 2 = 4 ∧ symDigitMap 10 4 = 8 ∧
    symDigitMap 10 8 = 7 ∧ symDigitMap 10 7 = 5 ∧ symDigitMap 10 5 = 1 := by
  decide

/-- Decidable 1-step mirrored run-digit transition graph on `Fin r → Fin b` (`Shadow as4` §2). -/
def stepRunVecBool (b r : ℕ) (u v : List ℕ) : Bool :=
  (u.length == r) && (v.length == r) &&
  (List.range (2 ^ r)).any (fun mask =>
    (List.range r).all (fun idx =>
      let cIn := (mask >>> idx) &&& 1
      let dLo := u.getD (r - 1 - idx) 0
      let dHi := u.getD idx 0
      v.getD idx 0 == steadyPairDigit b dLo dHi cIn))

/-- Fast closed-form 1-step outgoing pair list on `{0..9}^2` matching `stepRunVecBool 10 2`
(written without `/` or `%` so `Meta.whnf` never unfolds `WellFounded.fix`). -/
def succPairs10 (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  let s := p.1 + p.2
  if Nat.beq s 9 then [(0, 9), (9, 0), (0, 0), (9, 9)]
  else
    let v := s + if Nat.ble 10 s then 1 else 0
    let d := if Nat.ble 10 v then v - 10 else v
    [(d, d)]

def eqPairNat (p q : ℕ × ℕ) : Bool :=
  Nat.beq p.1 q.1 && Nat.beq p.2 q.2

def memPairNat (q : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | p :: ps => eqPairNat p q || memPairNat q ps

def eqQuadNat (u v : ℕ × ℕ × ℕ × ℕ) : Bool :=
  Nat.beq u.1 v.1 && Nat.beq u.2.1 v.2.1 &&
  Nat.beq u.2.2.1 v.2.2.1 && Nat.beq u.2.2.2 v.2.2.2

def memQuadNat (v : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | u :: us => eqQuadNat u v || memQuadNat v us

theorem succPairs10_eq_stepRunVecBool :
    ((List.range 10).all fun x =>
      (List.range 10).all fun y =>
        (List.range 10).all fun u =>
          (List.range 10).all fun v =>
            (memPairNat (u, v) (succPairs10 (x, y)) ==
              stepRunVecBool 10 2 [x, y] [u, v])) = true := by
  decide

/-- The 5 recurrent 2-run SCCs on `{0..9}^2` (`12` recurrent states, `88` transient states). -/
def base10TwoRunSCCs : List (List (ℕ × ℕ)) :=
  [ [(0, 0)],
    [(9, 9)],
    [(0, 9), (9, 0)],
    [(3, 3), (6, 6)],
    [(1, 1), (2, 2), (4, 4), (8, 8), (7, 7), (5, 5)] ]

/-- Check that `base10TwoRunSCCs` partitions the exact 12 recurrent states of `{0..9}^2`,
that all 88 remaining pairs transition immediately in 1 step into those 12 states without return,
and that each listed component is strongly connected. Only the component containing
`(0, 9)` and `(9, 0)` can have exits, to `(0, 0)` or `(9, 9)`. -/
def checkBase10TwoRunSCCs : Bool :=
  let recSet := base10TwoRunSCCs.flatten
  let step2 := fun p q : ℕ × ℕ => memPairNat q (succPairs10 p)
  Nat.beq base10TwoRunSCCs.length 5 &&
  Nat.beq recSet.length 12 &&
  (let rec nodup2 : List (ℕ × ℕ) → Bool
    | [] => true
    | p :: ps => !(memPairNat p ps) && nodup2 ps
   nodup2 recSet) &&
  (List.range 10).all (fun x =>
    (List.range 10).all (fun y =>
      let p := (x, y)
      if memPairNat p recSet then true
      else
        let outs := succPairs10 p
        !outs.isEmpty && outs.all (fun q => memPairNat q recSet))) &&
  base10TwoRunSCCs.all (fun comp =>
    (List.range comp.length).all (fun i =>
      let nxt := if Nat.beq (i + 1) comp.length then 0 else i + 1
      step2 (comp.getD i (0, 0)) (comp.getD nxt (0, 0)))) &&
  (List.range 5).all (fun i =>
    let comp := base10TwoRunSCCs.getD i []
    comp.all (fun p =>
      (succPairs10 p).all (fun q =>
        if Nat.beq i 2 then
          memPairNat q (base10TwoRunSCCs.getD 0 []) ||
          memPairNat q (base10TwoRunSCCs.getD 1 []) ||
          memPairNat q comp
        else memPairNat q comp)))

/-- **Shadow `as4` Theorem 1 (`base10_two_run_sccs_verified`)**: `{0..9}^2` decomposes into
`88` 1-step transient pairs and `12` recurrent pairs partitioned into the exact `5` SCCs
(`A_10 = {(0,9),(9,0)}`, `S_0`, `S_9`, `S_36`, `S_6cyc`). -/
theorem base10_two_run_sccs_verified : checkBase10TwoRunSCCs = true := by
  decide

/-- Cyclic index wrap for `n ∈ {1, 2, 6}` and `k < 12` without `Nat.mod` (`WellFounded.fix`). -/
def wrapIdx2 (k : ℕ) : ℕ :=
  match k with
  | 0 | 2 | 4 | 6 | 8 => 0
  | _ => 1

def wrapIdx6 (k : ℕ) : ℕ :=
  if Nat.ble (k + 1) 6 then k else k - 6

def wrapIdx (k n : ℕ) : ℕ :=
  if Nat.beq n 1 then 0 else if Nat.beq n 2 then wrapIdx2 k else wrapIdx6 k

/-- Explicit list of `33` pairwise-disjoint cyclic 4-run components in `{0..9}^4` (`144` valid
4-tuples, `9` asymmetric components of sizes `[2, 2, 2, 2, 4, 4, 4, 12, 12]`) constructed from
outer pair `(d_1, d_4)` and inner pair `(d_2, d_3)`. -/
def buildBase10FourRunSCCs : List (List (ℕ × ℕ × ℕ × ℕ)) :=
  let mk4 := fun (o i : ℕ × ℕ) => (o.1, i.1, i.2, o.2)
  let a10 := [(0, 9), (9, 0)]
  let detCycles := [ [(0, 0)], [(9, 9)], [(3, 3), (6, 6)],
                     [(1, 1), (2, 2), (4, 4), (8, 8), (7, 7), (5, 5)] ]
  let sccAA := [a10.flatMap (fun o => a10.map (fun i => mk4 o i))]
  let sccAD := detCycles.map (fun c => a10.flatMap (fun o => c.map (fun i => mk4 o i)))
  let sccDA := detCycles.map (fun c => a10.flatMap (fun i => c.map (fun o => mk4 o i)))
  let sccDD := detCycles.flatMap (fun c1 =>
    detCycles.flatMap (fun c2 =>
      let l1 := c1.length
      let l2 := c2.length
      let g := if Nat.beq l1 1 || Nat.beq l2 1 then 1
               else if Nat.beq l1 2 || Nat.beq l2 2 then 2 else 6
      let m := if Nat.beq l1 6 || Nat.beq l2 6 then 6
               else if Nat.beq l1 2 || Nat.beq l2 2 then 2 else 1
      (List.range g).map (fun shift =>
        (List.range m).map (fun t =>
          let i1 := wrapIdx t l1
          let i2 := wrapIdx (shift + t) l2
          mk4 (c1.getD i1 (0, 0)) (c2.getD i2 (0, 0))))))
  sccAA ++ sccAD ++ sccDA ++ sccDD

def pairwiseDistinct4 : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | u :: rest => !(memQuadNat u rest) && pairwiseDistinct4 rest

def disjoint4 (xs ys : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  xs.all (fun u => !memQuadNat u ys)

def isSingleQuadComp (target : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [u] => eqQuadNat u target
  | _ => false

def checkBase10FourRunSCCs : Bool :=
  let sccs := buildBase10FourRunSCCs
  let step2 := fun p q : ℕ × ℕ => memPairNat q (succPairs10 p)
  let step4 := fun u v : ℕ × ℕ × ℕ × ℕ =>
    step2 (u.1, u.2.2.2) (v.1, v.2.2.2) && step2 (u.2.1, u.2.2.1) (v.2.1, v.2.2.1)
  let asymComps := sccs.filter (fun comp =>
    comp.any (fun u => !Nat.beq u.1 u.2.2.2 || !Nat.beq u.2.1 u.2.2.1))
  let asymLengths := asymComps.map List.length
  let s0s9Eliminated := (sccs.filter (fun comp =>
    comp.all (fun u =>
      (Nat.beq u.1 0 && Nat.beq u.2.2.2 0) || (Nat.beq u.1 9 && Nat.beq u.2.2.2 9)))).length
  Nat.beq sccs.length 33 &&
  -- Exact size census: 4*1 + 10*2 + 3*4 + 14*6 + 2*12 = 144 states across 33 listed components
  Nat.beq (sccs.filter (fun c => Nat.beq c.length 1)).length 4 &&
  Nat.beq (sccs.filter (fun c => Nat.beq c.length 2)).length 10 &&
  Nat.beq (sccs.filter (fun c => Nat.beq c.length 4)).length 3 &&
  Nat.beq (sccs.filter (fun c => Nat.beq c.length 6)).length 14 &&
  Nat.beq (sccs.filter (fun c => Nat.beq c.length 12)).length 2 &&
  sccs.all (fun comp =>
    pairwiseDistinct4 comp &&
    comp.all (fun u =>
      Nat.ble (u.1 + 1) 10 && Nat.ble (u.2.1 + 1) 10 &&
      Nat.ble (u.2.2.1 + 1) 10 && Nat.ble (u.2.2.2 + 1) 10)) &&
  (List.range 33).all (fun i =>
    (List.range i).all (fun j =>
      disjoint4 (sccs.getD i []) (sccs.getD j []))) &&
  Nat.beq asymLengths.length 9 &&
  Nat.beq (asymLengths.filter (Nat.beq · 2)).length 4 &&
  Nat.beq (asymLengths.filter (Nat.beq · 4)).length 3 &&
  Nat.beq (asymLengths.filter (Nat.beq · 12)).length 2 &&
  Nat.beq s0s9Eliminated 10 &&
  sccs.any (isSingleQuadComp (9, 0, 0, 9)) &&
  sccs.any (isSingleQuadComp (0, 9, 9, 0)) &&
  sccs.all (fun comp =>
    !comp.isEmpty &&
    (List.range comp.length).all (fun idx =>
      let nxt := if Nat.beq (idx + 1) comp.length then 0 else idx + 1
      step4 (comp.getD idx (0, 0, 0, 0)) (comp.getD nxt (0, 0, 0, 0))))

/-- **Shadow `as4` Theorem 1 & Blind Corner #1 (`base10_four_run_sccs_verified`)**:
Verifies the inventory of the `33` listed pairwise-disjoint cyclic 4-run components in `{0..9}^4`
(`144` valid 4-tuples with size census `4×1 + 10×2 + 3×4 + 14×6 + 2×12`, `9` asymmetric
components of sizes `[2, 2, 2, 2, 4, 4, 4, 12, 12]`, `10` components having outer pair `(0,0)`
or `(9,9)`, 1-element self-looping entries `[(9, 0, 0, 9)]` and `[(0, 9, 9, 0)]`, and cyclic
connectivity inside each component under `step4`; transience of the remaining `9,856` states and
SCC maximality/isolation are not checked inside `checkBase10FourRunSCCs`). -/
theorem base10_four_run_sccs_verified : checkBase10FourRunSCCs = true := by
  decide

/-! ### Universal All-Period `(0, 0)` and `(b - 1, b - 1)` Outer No-Go (Shadow `as4` Theorem 2a) -/

/-- Exact `b^K`-window LSB addition identity (`Shadow as4` §3): on any `ValidMSB b` word `W` of
length `≥ K` (`1 ≤ K`), the bottom-`K` integer value `Z_val` of `revAddWord b W` satisfies
`Z_val(W') + a_K * b^K = Z_val(W) + A_rev(W)` with `1 ≤ A_rev(W) < b^K`. -/
theorem outer_window_lsb_identity {b K : ℕ} (_hb : 2 ≤ b) (hK : 1 ≤ K)
    {W : List ℕ} (hW : ValidMSB b W) (hlen : K ≤ W.length) :
    let Z_cur := Nat.ofDigits b (W.reverse.take K)
    let A_rev := Nat.ofDigits b (W.take K)
    let Z_nxt := Nat.ofDigits b ((revAddWord b W).reverse.take K)
    let a_K := (addLSBAux b (W.reverse.take K) (W.take K) 0).2
    1 ≤ A_rev ∧ A_rev < b ^ K ∧ Z_nxt + a_K * b ^ K = Z_cur + A_rev := by
  intro Z_cur A_rev Z_nxt a_K
  have htake_len1 : (W.reverse.take K).length = K := by simp [hlen]
  have htake_len2 : (W.take K).length = K := by simp [hlen]
  have hA_lt : A_rev < b ^ K := by
    have hlt := ofDigits_lt_pow_length
      (l := W.take K) (fun d hd => hW.2.1 d (List.mem_of_mem_take hd))
    rwa [htake_len2] at hlt
  have hA_pos : 1 ≤ A_rev := by
    rcases hW with ⟨hne, _, hhead⟩
    cases W with
    | nil => exact (hne rfl).elim
    | cons d₀ tl =>
      obtain ⟨k', rfl⟩ : ∃ k', K = k' + 1 := ⟨K - 1, by omega⟩
      have hd0 : 1 ≤ d₀ := by
        have : d₀ ≠ 0 := fun h => hhead (by simp [h])
        omega
      dsimp [A_rev]
      simp only [Nat.ofDigits_cons]
      omega
  have hsplit : addLSBAux b W.reverse W 0 =
      let r₁ := addLSBAux b (W.reverse.take K) (W.take K) 0
      let r₂ := addLSBAux b (W.reverse.drop K) (W.drop K) r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
    have hsp := addLSBAux_append b (W.reverse.take K) (W.take K) (W.reverse.drop K) (W.drop K) 0
      (htake_len1.trans htake_len2.symm)
    simpa only [List.take_append_drop] using hsp
  have hr1_len : (addLSBAux b (W.reverse.take K) (W.take K) 0).1.length = K := by
    rw [addLSBAux_length b _ _ 0 (by rw [htake_len1, htake_len2]), htake_len1]
  have hZnxt_eq : (revAddWord b W).reverse.take K =
      (addLSBAux b (W.reverse.take K) (W.take K) 0).1 := by
    unfold revAddWord
    rw [hsplit]
    dsimp only
    set r₁ := addLSBAux b (W.reverse.take K) (W.take K) 0
    set r₂ := addLSBAux b (W.reverse.drop K) (W.drop K) r₁.2
    cases r₂.2 with
    | zero =>
      simp only [finishMSB, List.reverse_reverse]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ c =>
      simp only [finishMSB, List.reverse_cons, List.reverse_reverse, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hval := ofDigits_addLSBAux b (W.reverse.take K) (W.take K) 0 (by rw [htake_len1, htake_len2])
  rw [htake_len1, add_zero] at hval
  refine ⟨hA_pos, hA_lt, ?_⟩
  dsimp [Z_nxt, Z_cur, A_rev, a_K]
  rw [hZnxt_eq]
  exact hval

/-- Helper: if a `ValidMSB b` periodic word sequence `W_0, ..., W_p` (`p ≥ 1`, `W_{t+1} = revAddWord b W_t`)
has constant bottom-`K` window at `t = 0` and `t = p` (`W_p.reverse.take K = W_0.reverse.take K`),
it CANNOT have `a_K(t) = 0` for all `t < p`, NOR `a_K(t) = 1` for all `t < p`. -/
theorem no_constant_window_carry_zero_or_one {b K p : ℕ} (hb : 2 ≤ b) (hK : 1 ≤ K) (hp : 1 ≤ p)
    {W : ℕ → List ℕ}
    (hvalid : ∀ t ≤ p, ValidMSB b (W t) ∧ K ≤ (W t).length)
    (hstep : ∀ t < p, W (t + 1) = revAddWord b (W t))
    (hclose : (W p).reverse.take K = (W 0).reverse.take K) :
    ¬ (∀ t < p, (addLSBAux b ((W t).reverse.take K) ((W t).take K) 0).2 = 0) ∧
    ¬ (∀ t < p, (addLSBAux b ((W t).reverse.take K) ((W t).take K) 0).2 = 1) := by
  let Z := fun t => Nat.ofDigits b ((W t).reverse.take K)
  have hZclose : Z p = Z 0 := congrArg (Nat.ofDigits b) hclose
  refine ⟨?_, ?_⟩
  · intro hall0
    have hmono : ∀ t ≤ p, Z 0 + t ≤ Z t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro hle
        have ih' := ih (by omega)
        have hid := outer_window_lsb_identity hb hK (hvalid t (by omega)).1 (hvalid t (by omega)).2
        rw [← hstep t (by omega), hall0 t (by omega)] at hid
        have h1 := hid.1
        have h3 := hid.2.2
        dsimp only [Z] at ih' ⊢
        omega
    have hp_ineq := hmono p (le_refl p)
    omega
  · intro hall1
    have hmono : ∀ t ≤ p, Z t + t ≤ Z 0 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro hle
        have ih' := ih (by omega)
        have hid := outer_window_lsb_identity hb hK (hvalid t (by omega)).1 (hvalid t (by omega)).2
        rw [← hstep t (by omega), hall1 t (by omega)] at hid
        have h2 := hid.2.1
        have h3 := hid.2.2
        dsimp only [Z] at ih' ⊢
        omega
    have hp_ineq := hmono p (le_refl p)
    omega

/-- Prefix length before the first positive-slope segment of `W`. -/
def leadConstBound : List Seg → ℕ
  | [] => 0
  | s :: ss => if 0 < s.slope then 0 else s.const.toNat + leadConstBound ss

theorem take_evalSegs_stabilizes_and_band {b : ℕ} :
    ∀ {W : List Seg} {K R : ℕ},
      (∀ s ∈ W, s.WellFormed b) →
      0 < totalSlope W →
      leadConstBound W ≤ K →
      K < leadConstBound W + R →
      ∀ {m₁ m₂ : ℕ}, wordThresh W + R ≤ m₁ → wordThresh W + R ≤ m₂ →
        (evalSegs W m₁).take (leadConstBound W + R) =
          (evalSegs W m₂).take (leadConstBound W + R) ∧
        leadConstBound W + R ≤ (evalSegs W m₁).length ∧
        ∃ hK : K < (evalSegs W m₁).length,
          (evalSegs W m₁)[K]'hK = (firstGrow W).getD 0
  | [], _, _, _, hsl, _, _, _, _, _, _ => by simp [totalSlope] at hsl
  | s :: ss, K, R, hwf, hsl, hlb, hub, m₁, m₂, hm₁, hm₂ => by
    simp only [wordThresh] at hm₁ hm₂
    have hs : s.WellFormed b := hwf s (List.mem_cons_self ..)
    have hss : ∀ x ∈ ss, x.WellFormed b := fun x hx => hwf x (List.mem_cons_of_mem s hx)
    by_cases hpos : 0 < s.slope
    · simp only [leadConstBound, hpos, ↓reduceIte, Nat.zero_add, firstGrow, Option.getD_some]
        at hlb hub ⊢
      have hslen₁ : (R : ℤ) ≤ s.lenInt m₁ := by
        unfold Seg.lenInt
        have ht1 : (2 - s.const) ≤ (s.thresh : ℤ) := by unfold Seg.thresh; omega
        have hm1_z : (s.thresh + R : ℤ) ≤ (m₁ : ℤ) := by exact_mod_cast (by omega : s.thresh + R ≤ m₁)
        have hmul : (1 : ℤ) * (m₁ : ℤ) ≤ (s.slope : ℤ) * (m₁ : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hslen₂ : (R : ℤ) ≤ s.lenInt m₂ := by
        unfold Seg.lenInt
        have ht1 : (2 - s.const) ≤ (s.thresh : ℤ) := by unfold Seg.thresh; omega
        have hm2_z : (s.thresh + R : ℤ) ≤ (m₂ : ℤ) := by exact_mod_cast (by omega : s.thresh + R ≤ m₂)
        have hmul : (1 : ℤ) * (m₂ : ℤ) ≤ (s.slope : ℤ) * (m₂ : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hR₁ : R ≤ (s.lenInt m₁).toNat := by omega
      have hR₂ : R ≤ (s.lenInt m₂).toNat := by omega
      have htake₁ : (evalSegs (s :: ss) m₁).take R = List.replicate R s.digit := by
        simp only [evalSegs, Seg.eval]
        rw [List.take_append_of_le_length (by simp [hR₁]), List.take_replicate, min_eq_left hR₁]
      have htake₂ : (evalSegs (s :: ss) m₂).take R = List.replicate R s.digit := by
        simp only [evalSegs, Seg.eval]
        rw [List.take_append_of_le_length (by simp [hR₂]), List.take_replicate, min_eq_left hR₂]
      have hlen_ge : R ≤ (evalSegs (s :: ss) m₁).length := by
        simp only [evalSegs, List.length_append, Seg.eval, List.length_replicate]
        omega
      refine ⟨htake₁.trans htake₂.symm, hlen_ge, ⟨by omega, ?_⟩⟩
      simp only [evalSegs, Seg.eval]
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · have hs0 : s.slope = 0 := by omega
      have hsc : 1 ≤ s.const := by rcases hs.2 with h1 | h2 <;> omega
      simp only [leadConstBound, hpos, ↓reduceIte, firstGrow] at hlb hub ⊢
      have hsl' : 0 < totalSlope ss := by simpa [totalSlope, hs0] using hsl
      have hseval : ∀ m, s.eval m = List.replicate s.const.toNat s.digit := by
        intro m; simp [Seg.eval, Seg.lenInt, hs0]
      have ih := take_evalSegs_stabilizes_and_band (K := K - s.const.toNat) (R := R)
        hss hsl' (by omega) (by omega)
        (m₁ := m₁) (m₂ := m₂) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalSegs, hseval]
        have hadd_eq : s.const.toNat + (leadConstBound ss + R) =
            (List.replicate s.const.toNat s.digit).length + (leadConstBound ss + R) := by simp
        rw [Nat.add_assoc, hadd_eq, List.take_append, List.take_append]
        simp only [Nat.add_sub_cancel_left, ih.1]
      · simp only [evalSegs, hseval, List.length_append, List.length_replicate]
        have := ih.2.1; omega
      · rcases ih.2.2 with ⟨hK', hval'⟩
        refine ⟨by simp only [evalSegs, hseval, List.length_append, List.length_replicate]; omega, ?_⟩
        simp only [evalSegs, hseval]
        rw [List.getElem_append_right (by simp; omega)]
        simpa using hval'

theorem addLSBAux_last_carry_zero {b : ℕ} (hb : 2 ≤ b) :
    ∀ (xs ys : List ℕ) (c : ℕ), xs.length = ys.length →
      (∀ d ∈ xs, d < b) → (∀ d ∈ ys, d < b) → c ≤ 1 →
      (addLSBAux b (xs ++ [0]) (ys ++ [0]) c).2 = 0 := by
  intro xs ys c hlen hxs hys hc
  rw [addLSBAux_append b xs ys [0] [0] c hlen]
  have hc1 : (addLSBAux b xs ys c).2 ≤ 1 :=
    addLSBAux_carry_le (by omega) xs ys c hlen hxs hys hc
  dsimp only
  simp only [addLSBAux, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

theorem addLSBAux_last_two_carry_one {b : ℕ} (hb : 2 ≤ b) :
    ∀ (xs ys : List ℕ) (c : ℕ), xs.length = ys.length →
      (∀ d ∈ xs, d < b) → (∀ d ∈ ys, d < b) → c ≤ 1 →
      (addLSBAux b (xs ++ [b - 1, b - 1]) (ys ++ [b - 1, b - 1]) c).2 = 1 := by
  intro xs ys c hlen hxs hys hc
  rw [addLSBAux_append b xs ys [b - 1, b - 1] [b - 1, b - 1] c hlen]
  have hc1 : (addLSBAux b xs ys c).2 ≤ 1 :=
    addLSBAux_carry_le (by omega) xs ys c hlen hxs hys hc
  have hgen := addLSBAux_replicate_gen hb (dLo := b - 1) (dHi := b - 1)
    (c := (addLSBAux b xs ys c).2) (by omega) (by omega) (by omega) hc1 (L := 2) (by omega)
  dsimp only
  simpa [List.replicate] using congrArg Prod.snd hgen

/-- **Shadow `as4` Theorem 2a Part 1 (`outer_zero_zero_impossible`) — 100% UNCONDITIONAL**:
In **EVERY** base `b ≥ 2` (even OR odd!), for **EVERY** run count `k ≥ 1`, **EVERY** period
`p ≥ 1`, arbitrary positive slopes, and arbitrary finite block widths, **NO** valid closed `k`-run
periodic template has outermost run pair `(u_0, v_0) = (0, 0)`. -/
theorem outer_zero_zero_impossible {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) :
    ¬ (T.runDigit ⟨0, hV.2.1⟩ = 0 ∧
        T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 0) := by
  intro ⟨hu0, hv0⟩
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hCpos : 0 < (slopeProfile T.canonSegs).length := by
    rw [slopeProfile_length]; exact hV.totalSlope_pos
  let C := (slopeProfile T.canonSegs).length
  have hlen_t : ∀ t, (slopeProfile (symWordIter T.b t T.canonSegs)).length = C :=
    fun t => (symWordIter_spec hb t hcan0).2.2.2.1
  -- Show u_t = 0 and v_t = 0 for all t!
  have huv_zero : ∀ t, T.outerFirstDigit t = 0 ∧ T.outerLastDigit t = 0 := by
    intro t
    induction t with
    | zero =>
      rw [hV.outerDigits_zero.1, hV.outerDigits_zero.2]
      exact ⟨hu0, hv0⟩
    | succ t ih =>
      have hct := (symWordIter_spec hb t hcan0).1
      have hf2 := (symRevAddStep_spec hb hct.1).2.2.2.2.1
      have hget := forall₂_zip_getElem hf2
      have hu_eq : ∀ s, T.outerFirstDigit s =
          (slopeProfile (symWordIter T.b s T.canonSegs))[0]'(by rw [hlen_t]; exact hCpos) := by
        intro s; unfold KRunTemplate.outerFirstDigit; rw [firstGrow_eq_slopeProfile_head?]
        exact head?_getD_eq_getElem_zero _ _
      have hv_eq : ∀ s, T.outerLastDigit s =
          (slopeProfile (symWordIter T.b s T.canonSegs))[C - 1]'(by rw [hlen_t]; omega) := by
        intro s; unfold KRunTemplate.outerLastDigit; rw [lastGrow_eq_slopeProfile_getLast?]
        have hne : slopeProfile (symWordIter T.b s T.canonSegs) ≠ [] := by
          intro hnil; have := hlen_t s; rw [hnil] at this; simp at this; omega
        rw [List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem]
        congr 1; rw [hlen_t]
      rcases hget.2 0 (by rw [hlen_t]; exact hCpos) with ⟨c₁, _, heq₁⟩
      rcases hget.2 (C - 1) (by rw [hlen_t]; omega) with ⟨c₂, _, heq₂⟩
      have h1 : T.outerFirstDigit (t + 1) =
          steadyPairDigit T.b (T.outerLastDigit t) (T.outerFirstDigit t) c₁ := by
        rw [hu_eq (t + 1), hv_eq t, hu_eq t]; simp only [symWordIter_succ]
        convert heq₁ using 2; congr 1; rw [hlen_t]; omega
      have h2 : T.outerLastDigit (t + 1) =
          steadyPairDigit T.b (T.outerFirstDigit t) (T.outerLastDigit t) c₂ := by
        rw [hv_eq (t + 1), hu_eq t, hv_eq t]; simp only [symWordIter_succ]
        convert heq₂ using 2; congr 1; rw [hlen_t]; omega
      have h00 : ∀ c, steadyPairDigit T.b 0 0 c = 0 := by
        intro c; unfold steadyPairDigit
        have hne : 0 + 0 ≠ T.b - 1 := by omega
        have hnb : ¬ T.b ≤ 0 + 0 := by omega
        simp [hne, hnb]
      rw [h1, h2, ih.1, ih.2, h00, h00]
      exact ⟨rfl, rfl⟩
  -- Choose outer window width K = L₀ + 1
  let Wt := fun t => symWordIter T.b t T.canonSegs
  let L₀ := (Finset.range (p + 1)).sup (fun t =>
    max (leadConstBound (Wt t)) (leadConstBound (Wt t).reverse))
  let K := L₀ + 1
  have hK : 1 ≤ K := by omega
  let Wmax := (Finset.range (p + 1)).sup (fun t =>
    max (wordThresh (Wt t)) (wordThresh (Wt t).reverse))
  rcases (symWordIter_spec hb p hcan0).2.2.2.2 with ⟨Mp, _⟩
  let M_iter := (Finset.range (p + 1)).sup (fun t =>
    Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2)
  let m := max T.m0 (max (wordThresh T.toRawSegs) (max M_iter (Wmax + K + 2)))
  have hm0 : T.m0 ≤ m := le_max_left _ _
  have hm_raw : wordThresh T.toRawSegs ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_iter : ∀ t ≤ p, evalSegs (Wt t) m = (revAddWord T.b)^[t] (T.evalWord m) := by
    intro t ht
    have ht_mem : t ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hle_M : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun s => Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2) ht_mem
    have hm_t : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ m :=
      le_trans hle_M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hspec := Classical.choose_spec (symWordIter_spec hb t hcan0).2.2.2.2 m hm_t
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
    rw [hspec.1, hev]
  let Wseq := fun t => (revAddWord T.b)^[t] (T.evalWord m)
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm0
  have hW_band : ∀ t ≤ p, K ≤ (Wseq t).length ∧
      ∃ h1 : K - 1 < (Wseq t).length, ∃ h2 : K - 1 < (Wseq t).reverse.length,
        (Wseq t)[K - 1]'h1 = 0 ∧ ((Wseq t).reverse)[K - 1]'h2 = 0 := by
    intro t ht
    have ht_mem : t ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hL_le : max (leadConstBound (Wt t)) (leadConstBound (Wt t).reverse) ≤ L₀ :=
      Finset.le_sup (f := fun s => max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse)) ht_mem
    have hW_le : max (wordThresh (Wt t)) (wordThresh (Wt t).reverse) ≤ Wmax :=
      Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) ht_mem
    have hm_big : Wmax + K + 2 ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hct := (symWordIter_spec hb t hcan0).1
    have hsl_t : 0 < totalSlope (Wt t) := by
      rw [(symWordIter_spec hb t hcan0).2.1]; exact hV.totalSlope_pos
    have hb1 := take_evalSegs_stabilizes_and_band (W := Wt t) (K := L₀) (R := K - leadConstBound (Wt t))
      hct.1 hsl_t (by omega) (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
    have hb2 := take_evalSegs_stabilizes_and_band (W := (Wt t).reverse) (K := L₀)
      (R := K - leadConstBound (Wt t).reverse)
      (fun s hs => hct.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hsl_t) (by omega) (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
    have hlen_ge : K ≤ (evalSegs (Wt t) m).length := by
      have := hb1.2.1; omega
    have hlen_w : K ≤ (Wseq t).length := by
      dsimp only [Wseq]
      rwa [← hm_iter t ht]
    rcases hb1.2.2 with ⟨hk1, hv1⟩
    rcases hb2.2.2 with ⟨hk2, hv2⟩
    have hfg : (firstGrow (Wt t)).getD 0 = 0 := (huv_zero t).1
    have hlg : (firstGrow (Wt t).reverse).getD 0 = 0 := (huv_zero t).2
    rw [hfg] at hv1
    rw [hlg] at hv2
    refine ⟨hlen_w, ?_⟩
    have heq_w : evalSegs (Wt t) m = Wseq t := hm_iter t ht
    have heq_r : evalSegs (Wt t).reverse m = (Wseq t).reverse := by
      rw [← evalSegs_reverse, heq_w]
    have hKsub : K - 1 = L₀ := by omega
    refine ⟨by omega, by simp; omega, ?_, ?_⟩
    · simp only [hKsub]
      exact (getElem_of_eq heq_w.symm).trans hv1
    · simp only [hKsub]
      exact (getElem_of_eq heq_r.symm).trans hv2
  -- Check window closure at t = p
  have hWp_eq : Wseq p = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) :=
      hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
    apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m p) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB hb hval_m p]
    exact hCl.2.2 m hm0
  have hclose_K : (Wseq p).reverse.take K = (Wseq 0).reverse.take K := by
    have h0_mem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hL0 : leadConstBound (Wt 0).reverse ≤ L₀ :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun s => max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse)) h0_mem)
    have hW0 : wordThresh (Wt 0).reverse ≤ Wmax :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h0_mem)
    have hm_big : Wmax + K + 2 ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs.reverse)
      (K := L₀) (R := K - leadConstBound T.canonSegs.reverse)
      (fun s hs => hcan0.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hV.totalSlope_pos)
      hL0 (by omega) (m₁ := m + Δ) (m₂ := m)
      (by dsimp [Wt, symWordIter] at hW0; omega)
      (by dsimp [Wt, symWordIter] at hW0; omega)).1
    have hsub_add : leadConstBound T.canonSegs.reverse + (K - leadConstBound T.canonSegs.reverse) = K := by
      dsimp [Wt, symWordIter] at hL0; omega
    rw [hsub_add, ← evalSegs_reverse, ← evalSegs_reverse] at hstab
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    rw [hWp_eq]
    simpa [Wseq, KRunTemplate.evalWord] using hstab
  have hno := (no_constant_window_carry_zero_or_one hb hK hCl.1
    (fun t ht => ⟨revAddWord_iterate_valid hb hval_m t, (hW_band t ht).1⟩)
    (fun t _ => Function.iterate_succ_apply' (revAddWord T.b) t (T.evalWord m))
    hclose_K).1
  apply hno
  intro t ht
  rcases (hW_band t (by omega)).2 with ⟨h1, h2, hd1, hd2⟩
  have hval_t := revAddWord_iterate_valid hb hval_m t
  have hsplit1 : (Wseq t).reverse.take K = (Wseq t).reverse.take (K - 1) ++ [0] := by
    have hk : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hk]
    rw [List.take_add_one, List.getElem?_eq_getElem h2, hd2]
    rfl
  have hsplit2 : (Wseq t).take K = (Wseq t).take (K - 1) ++ [0] := by
    have hk : K = (K - 1) + 1 := by omega
    conv_lhs => rw [hk]
    rw [List.take_add_one, List.getElem?_eq_getElem h1, hd1]
    rfl
  rw [hsplit1, hsplit2]
  exact addLSBAux_last_carry_zero hb _ _ 0 (by simp)
    (fun d hd => hval_t.2.1 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun d hd => hval_t.2.1 d (List.mem_of_mem_take hd)) (by omega)

/-- **Shadow `as4` Theorem 2a Part 2 (`outer_max_max_impossible`) — 100% UNCONDITIONAL**:
In **EVERY** base `b ≥ 2` (even OR odd!), for **EVERY** run count `k ≥ 1`, **EVERY** period
`p ≥ 1`, arbitrary positive slopes, and arbitrary finite block widths, **NO** valid closed `k`-run
periodic template has outermost run pair `(u_0, v_0) = (b - 1, b - 1)`. -/
theorem outer_max_max_impossible {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) :
    ¬ (T.runDigit ⟨0, hV.2.1⟩ = T.b - 1 ∧
        T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = T.b - 1) := by
  intro ⟨hu0, hv0⟩
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hCpos : 0 < (slopeProfile T.canonSegs).length := by
    rw [slopeProfile_length]; exact hV.totalSlope_pos
  let C := (slopeProfile T.canonSegs).length
  have hlen_t : ∀ t, (slopeProfile (symWordIter T.b t T.canonSegs)).length = C :=
    fun t => (symWordIter_spec hb t hcan0).2.2.2.1
  have huv_max : ∀ t, T.outerFirstDigit t = T.b - 1 ∧ T.outerLastDigit t = T.b - 1 := by
    intro t
    induction t with
    | zero =>
      rw [hV.outerDigits_zero.1, hV.outerDigits_zero.2]
      exact ⟨hu0, hv0⟩
    | succ t ih =>
      have hct := (symWordIter_spec hb t hcan0).1
      have hf2 := (symRevAddStep_spec hb hct.1).2.2.2.2.1
      have hget := forall₂_zip_getElem hf2
      have hu_eq : ∀ s, T.outerFirstDigit s =
          (slopeProfile (symWordIter T.b s T.canonSegs))[0]'(by rw [hlen_t]; exact hCpos) := by
        intro s; unfold KRunTemplate.outerFirstDigit; rw [firstGrow_eq_slopeProfile_head?]
        exact head?_getD_eq_getElem_zero _ _
      have hv_eq : ∀ s, T.outerLastDigit s =
          (slopeProfile (symWordIter T.b s T.canonSegs))[C - 1]'(by rw [hlen_t]; omega) := by
        intro s; unfold KRunTemplate.outerLastDigit; rw [lastGrow_eq_slopeProfile_getLast?]
        have hne : slopeProfile (symWordIter T.b s T.canonSegs) ≠ [] := by
          intro hnil; have := hlen_t s; rw [hnil] at this; simp at this; omega
        rw [List.getLast?_eq_some_getLast hne, Option.getD_some, List.getLast_eq_getElem]
        congr 1; rw [hlen_t]
      rcases hget.2 0 (by rw [hlen_t]; exact hCpos) with ⟨c₁, _, heq₁⟩
      rcases hget.2 (C - 1) (by rw [hlen_t]; omega) with ⟨c₂, _, heq₂⟩
      have h1 : T.outerFirstDigit (t + 1) =
          steadyPairDigit T.b (T.outerLastDigit t) (T.outerFirstDigit t) c₁ := by
        rw [hu_eq (t + 1), hv_eq t, hu_eq t]; simp only [symWordIter_succ]
        convert heq₁ using 2; congr 1; rw [hlen_t]; omega
      have h2 : T.outerLastDigit (t + 1) =
          steadyPairDigit T.b (T.outerFirstDigit t) (T.outerLastDigit t) c₂ := by
        rw [hv_eq (t + 1), hu_eq t, hv_eq t]; simp only [symWordIter_succ]
        convert heq₂ using 2; congr 1; rw [hlen_t]; omega
      have hbb : ∀ c, steadyPairDigit T.b (T.b - 1) (T.b - 1) c = T.b - 1 := by
        intro c; unfold steadyPairDigit
        have hne : (T.b - 1) + (T.b - 1) ≠ T.b - 1 := by omega
        have hge : T.b ≤ (T.b - 1) + (T.b - 1) := by omega
        have hsp : (T.b - 1) + (T.b - 1) + 1 = (T.b - 1) + T.b := by omega
        simp only [hne, hge, ↓reduceIte, hsp, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, ih.1, ih.2, hbb, hbb]
      exact ⟨rfl, rfl⟩
  -- Choose outer window width K = L₀ + 2 so columns L₀ and L₀ + 1 both hold b - 1!
  let Wt := fun t => symWordIter T.b t T.canonSegs
  let L₀ := (Finset.range (p + 1)).sup (fun t =>
    max (leadConstBound (Wt t)) (leadConstBound (Wt t).reverse))
  let K := L₀ + 2
  have hK : 1 ≤ K := by omega
  let Wmax := (Finset.range (p + 1)).sup (fun t =>
    max (wordThresh (Wt t)) (wordThresh (Wt t).reverse))
  let M_iter := (Finset.range (p + 1)).sup (fun t =>
    Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2)
  let m := max T.m0 (max (wordThresh T.toRawSegs) (max M_iter (Wmax + K + 2)))
  have hm0 : T.m0 ≤ m := le_max_left _ _
  have hm_raw : wordThresh T.toRawSegs ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_iter : ∀ t ≤ p, evalSegs (Wt t) m = (revAddWord T.b)^[t] (T.evalWord m) := by
    intro t ht
    have ht_mem : t ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hle_M : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun s => Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2) ht_mem
    have hm_t : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ m :=
      le_trans hle_M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hspec := Classical.choose_spec (symWordIter_spec hb t hcan0).2.2.2.2 m hm_t
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
    rw [hspec.1, hev]
  let Wseq := fun t => (revAddWord T.b)^[t] (T.evalWord m)
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm0
  have hW_band : ∀ t ≤ p, K ≤ (Wseq t).length ∧
      ∀ q ∈ ({L₀, L₀ + 1} : Finset ℕ),
        ∃ h1 : q < (Wseq t).length, ∃ h2 : q < (Wseq t).reverse.length,
          (Wseq t)[q]'h1 = T.b - 1 ∧ ((Wseq t).reverse)[q]'h2 = T.b - 1 := by
    intro t ht
    have ht_mem : t ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hL_le : max (leadConstBound (Wt t)) (leadConstBound (Wt t).reverse) ≤ L₀ :=
      Finset.le_sup (f := fun s => max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse)) ht_mem
    have hW_le : max (wordThresh (Wt t)) (wordThresh (Wt t).reverse) ≤ Wmax :=
      Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) ht_mem
    have hm_big : Wmax + K + 2 ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hct := (symWordIter_spec hb t hcan0).1
    have hsl_t : 0 < totalSlope (Wt t) := by
      rw [(symWordIter_spec hb t hcan0).2.1]; exact hV.totalSlope_pos
    have hb1_0 := take_evalSegs_stabilizes_and_band (W := Wt t) (K := L₀) (R := K - leadConstBound (Wt t))
      hct.1 hsl_t (by omega) (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
    have hlen_ge : K ≤ (Wseq t).length := by
      dsimp only [Wseq]
      rw [← hm_iter t ht]
      have := hb1_0.2.1
      omega
    refine ⟨hlen_ge, fun q hq => ?_⟩
    have hq_bounds : L₀ ≤ q ∧ q < K := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> omega
    have hb_q1 := take_evalSegs_stabilizes_and_band (W := Wt t) (K := q) (R := K - leadConstBound (Wt t))
      hct.1 hsl_t (by omega) (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
      (by have := le_trans (le_max_left _ _) hW_le; omega)
    have hb_q2 := take_evalSegs_stabilizes_and_band (W := (Wt t).reverse) (K := q)
      (R := K - leadConstBound (Wt t).reverse)
      (fun s hs => hct.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hsl_t) (by omega) (by omega) (m₁ := m) (m₂ := m)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
      (by have := le_trans (le_max_right _ _) hW_le; omega)
    rcases hb_q1.2.2 with ⟨_, hv1⟩
    rcases hb_q2.2.2 with ⟨_, hv2⟩
    have hfg : (firstGrow (Wt t)).getD 0 = T.b - 1 := (huv_max t).1
    have hlg : (firstGrow (Wt t).reverse).getD 0 = T.b - 1 := (huv_max t).2
    rw [hfg] at hv1; rw [hlg] at hv2
    have heq_w : evalSegs (Wt t) m = Wseq t := hm_iter t ht
    have heq_r : evalSegs (Wt t).reverse m = (Wseq t).reverse := by
      rw [← evalSegs_reverse, heq_w]
    refine ⟨by omega, by simp; omega, ?_, ?_⟩
    · exact (getElem_of_eq heq_w.symm).trans hv1
    · exact (getElem_of_eq heq_r.symm).trans hv2
  have hWp_eq : Wseq p = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) :=
      hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
    apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m p) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB hb hval_m p]
    exact hCl.2.2 m hm0
  have hclose_K : (Wseq p).reverse.take K = (Wseq 0).reverse.take K := by
    have h0_mem : 0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have hL0 : leadConstBound (Wt 0).reverse ≤ L₀ :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun s => max (leadConstBound (Wt s)) (leadConstBound (Wt s).reverse)) h0_mem)
    have hW0 : wordThresh (Wt 0).reverse ≤ Wmax :=
      le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h0_mem)
    have hm_big : Wmax + K + 2 ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs.reverse)
      (K := L₀) (R := K - leadConstBound T.canonSegs.reverse)
      (fun s hs => hcan0.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hV.totalSlope_pos)
      hL0 (by omega) (m₁ := m + Δ) (m₂ := m)
      (by dsimp [Wt, symWordIter] at hW0; omega)
      (by dsimp [Wt, symWordIter] at hW0; omega)).1
    have hsub_add : leadConstBound T.canonSegs.reverse + (K - leadConstBound T.canonSegs.reverse) = K := by
      dsimp [Wt, symWordIter] at hL0; omega
    rw [hsub_add, ← evalSegs_reverse, ← evalSegs_reverse] at hstab
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    rw [hWp_eq]
    simpa [Wseq, KRunTemplate.evalWord] using hstab
  have hno := (no_constant_window_carry_zero_or_one hb hK hCl.1
    (fun t ht => ⟨revAddWord_iterate_valid hb hval_m t, (hW_band t ht).1⟩)
    (fun t _ => Function.iterate_succ_apply' (revAddWord T.b) t (T.evalWord m))
    hclose_K).2
  apply hno
  intro t ht
  have hb_t := (hW_band t (by omega)).2
  rcases hb_t L₀ (by simp) with ⟨h1_0, h2_0, hd1_0, hd2_0⟩
  rcases hb_t (L₀ + 1) (by simp) with ⟨h1_1, h2_1, hd1_1, hd2_1⟩
  have hval_t := revAddWord_iterate_valid hb hval_m t
  have hsplit1 : (Wseq t).reverse.take K =
      (Wseq t).reverse.take L₀ ++ [T.b - 1, T.b - 1] := by
    have hk : K = (L₀ + 1) + 1 := rfl
    conv_lhs => rw [hk]
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h2_0,
      List.getElem?_eq_getElem h2_1, hd2_0, hd2_1, List.append_assoc]
    rfl
  have hsplit2 : (Wseq t).take K = (Wseq t).take L₀ ++ [T.b - 1, T.b - 1] := by
    have hk : K = (L₀ + 1) + 1 := rfl
    conv_lhs => rw [hk]
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem h1_0,
      List.getElem?_eq_getElem h1_1, hd1_0, hd1_1, List.append_assoc]
    rfl
  rw [hsplit1, hsplit2]
  exact addLSBAux_last_two_carry_one hb _ _ 0 (by simp)
    (fun d hd => hval_t.2.1 d (List.mem_reverse.mp (List.mem_of_mem_take hd)))
    (fun d hd => hval_t.2.1 d (List.mem_of_mem_take hd)) (by omega)

end LychrelBase10NoGo

