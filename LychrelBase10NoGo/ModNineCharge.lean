/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo.Defs
public import LychrelBase10NoGo.BandRigidity
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 3: Mod-9 Inner-Block Charge & Slope Quantization

Formalizes digit sum modulo `9` (`digitSumMod9`) and the inner growing digit-sum slope
`μ := ∑_{j=2}^{k-1} c_j d_j mod 9` (`KRunTemplate.innerSlopeMod9`) for any `OUTER_PROP` `k`-run
(`k ≥ 2`) Base-10 periodic reverse-and-add template of period `p ≥ 1` and parameter shift `Δ ≥ 1`
(`m1-report.md` §2, Theorem 3).

Main unconditional theorems (valid for ALL `p ≥ 1`, `Δ ≥ 1`, arbitrary positive slopes, and
arbitrary finite boundary/junction/center blocks `A_0, ..., A_k`):
1. `mod9_slope_quantization` & `mod9_slope_quantization_nat`:
   `((2 : ZMod 9) ^ p - 1) * μ = 0` and `((2 ^ p - 1) * μ_nat) % 9 = 0`.
2. `mod9_charge_quantization`:
   `((2 : ZMod 9) ^ p - 1) * S_9(W_0(m_0)) = μ * Δ`.
3. `mod9_inner_slope_zero_of_odd`:
   When `p` is odd (`e.g. p = 11`), `IsUnit ((2 : ZMod 9) ^ p - 1)`, forcing `μ = 0` in `ZMod 9`
   (`μ_nat % 9 = 0`).
4. `mod9_slope_mul_delta_zero_of_six_dvd` & `three_run_central_digit_forced_extremal_of_six_dvd`:
   When `6 ∣ p` (`p = 6, 12, 18, 24, ...`), `(2 : ZMod 9) ^ p = 1`, forcing `μ * Δ = 0` in `ZMod 9`
   **unconditionally** (independent of ALL finite blocks `A_0, ..., A_k`!), and eliminating **all
   eight nonzero non-9 central digits `d_0 ∈ {1, 2, 3, 4, 5, 6, 7, 8}`** — including the period-2
   `{3, 6}` firewall of Regime `(R1)` — for every 3-run `OUTER_PROP` template with
   `Nat.Coprime (c_2 * Δ) 9`.
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. Base-10 Digit Sum Modulo 9 & Reverse-and-Add Doubling Law -/

theorem ten_cast_zmod9 : (10 : ZMod 9) = 1 := by decide

theorem nine_cast_zmod9 : (9 : ZMod 9) = 0 := by decide

/-- `Nat.ofDigits 10 l` equals the sum of digits of `l` in `ZMod 9`. -/
theorem ofDigits_ten_zmod9 :
    ∀ l : List ℕ, ((Nat.ofDigits 10 l : ℕ) : ZMod 9) = (l.sum : ZMod 9)
  | [] => by simp
  | a :: tl => by
    rw [Nat.ofDigits_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      ofDigits_ten_zmod9 tl, Nat.cast_add]
    have h10 : ((10 : ℕ) : ZMod 9) = 1 := by decide
    rw [h10, one_mul]

/-- `ofDigitsMSB 10 ds` equals `digitSumMod9 ds` in `ZMod 9`. -/
theorem ofDigitsMSB_ten_zmod9 (ds : List ℕ) :
    (ofDigitsMSB 10 ds : ZMod 9) = digitSumMod9 ds := by
  unfold ofDigitsMSB digitSumMod9
  rw [ofDigits_ten_zmod9, List.sum_reverse]

/-- Digit sum of concatenated words in `ZMod 9`. -/
theorem digitSumMod9_append (xs ys : List ℕ) :
    digitSumMod9 (xs ++ ys) = digitSumMod9 xs + digitSumMod9 ys := by
  unfold digitSumMod9
  rw [List.sum_append, Nat.cast_add]

/-- Digit sum of a replicated digit run `d^n` in `ZMod 9`. -/
theorem digitSumMod9_replicate (n d : ℕ) :
    digitSumMod9 (List.replicate n d) = (n : ZMod 9) * (d : ZMod 9) := by
  unfold digitSumMod9
  rw [List.sum_replicate, smul_eq_mul, Nat.cast_mul]

/-- Base-10 digit reversal preserves residue modulo `9` for EVERY `n : ℕ`. -/
theorem revNat_ten_zmod9 (n : ℕ) :
    (revNat 10 n : ZMod 9) = (n : ZMod 9) := by
  unfold revNat
  rw [ofDigits_ten_zmod9, List.sum_reverse, ← ofDigits_ten_zmod9, Nat.ofDigits_digits]

/-- One Base-10 reverse-and-add step multiplies residue modulo `9` by `2`. -/
theorem revAddStep_ten_zmod9 (n : ℕ) :
    (revAddStep 10 n : ZMod 9) = 2 * (n : ZMod 9) := by
  unfold revAddStep
  rw [Nat.cast_add, revNat_ten_zmod9]
  ring

/-- `p` Base-10 reverse-and-add steps multiply residue modulo `9` by `2 ^ p`. -/
theorem revAddStep_ten_iterate_zmod9 (p n : ℕ) :
    (((revAddStep 10)^[p] n : ℕ) : ZMod 9) = (2 : ZMod 9) ^ p * (n : ZMod 9) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply, ih, revAddStep_ten_zmod9, pow_succ]
    ring

/-! ## 2. `OUTER_PROP` Base-10 Templates & Inner Growing Slope `μ` -/

/-- By Theorem 1 (`base10_non_extremal_prop_impossible`), ANY valid closed Base-10 `k`-run template
(`k ≥ 2`) whose outer run digits sum to `9` automatically satisfies `IsOuterProp10`. -/
theorem KRunTemplate.IsOuterProp10.of_outer_sum_nine {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hCl : T.Closes p Δ) (hk2 : 2 ≤ T.k)
    (hsum : T.runDigit ⟨0, hV.2.1⟩ + T.runDigit ⟨T.k - 1, by have := hV.2.1; omega⟩ = 9) :
    T.IsOuterProp10 := by
  have hprop := base10_non_extremal_prop_impossible hV hb10 hCl hsum
  exact ⟨hb10, hk2, hprop⟩

theorem evalSegs_blockToSegs_indep :
    ∀ (blk : List ℕ) (a b : ℕ),
      evalSegs (blockToSegs blk) a = evalSegs (blockToSegs blk) b
  | [], _, _ => rfl
  | d :: ds, a, b => by
    simp [blockToSegs, evalSegs, Seg.eval, Seg.lenInt, evalSegs_blockToSegs_indep ds a b]

/-- Exact linear evolution of `digitSumMod9` across `buildTemplateSegs` for `m ≥ m_0`. -/
theorem digitSumMod9_buildTemplateSegs :
    ∀ (k : ℕ) (blocks : Fin (k + 1) → List ℕ) (runDigit slope : Fin k → ℕ)
      (offset : Fin k → ℤ) (m0 m : ℕ),
      m0 ≤ m →
      (∀ j : Fin k, 0 ≤ (slope j : ℤ) * (m0 : ℤ) + offset j) →
      (∀ j : Fin k, 0 ≤ (slope j : ℤ) * (m : ℤ) + offset j) →
      digitSumMod9 (evalSegs (buildTemplateSegs k blocks runDigit slope offset) m) =
        digitSumMod9 (evalSegs (buildTemplateSegs k blocks runDigit slope offset) m0) +
          (∑ j : Fin k, (slope j : ZMod 9) * (runDigit j : ZMod 9)) *
            ((m - m0 : ℕ) : ZMod 9)
  | 0, blocks, _, _, _, m0, m, _, _, _ => by
    simp [buildTemplateSegs, evalSegs_blockToSegs_indep (blocks 0) m m0]
  | k + 1, blocks, runDigit, slope, offset, m0, m, hm, hnn0, hnn => by
    have ih := digitSumMod9_buildTemplateSegs k
      (fun i => blocks i.succ) (fun j => runDigit j.succ)
      (fun j => slope j.succ) (fun j => offset j.succ)
      m0 m hm (fun j => hnn0 j.succ) (fun j => hnn j.succ)
    have h0_m0 : 0 ≤ (slope 0 : ℤ) * (m0 : ℤ) + offset 0 := hnn0 0
    have hlen_diff :
        ((slope 0 : ℤ) * (m : ℤ) + offset 0).toNat =
          ((slope 0 : ℤ) * (m0 : ℤ) + offset 0).toNat + slope 0 * (m - m0) := by
      have hsub : (m : ℤ) = (m0 : ℤ) + ((m - m0 : ℕ) : ℤ) := by omega
      have hsplit : (slope 0 : ℤ) * (m : ℤ) + offset 0 =
          ((slope 0 : ℤ) * (m0 : ℤ) + offset 0) + ((slope 0 * (m - m0) : ℕ) : ℤ) := by
        rw [hsub, Nat.cast_mul]
        ring
      rw [hsplit, Int.toNat_add h0_m0 (by positivity), Int.toNat_natCast]
    simp only [buildTemplateSegs, evalSegs_append, digitSumMod9_append, evalSegs,
      Seg.eval, Seg.lenInt, List.append_nil, digitSumMod9_replicate, hlen_diff,
      Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_succ,
      evalSegs_blockToSegs_indep (blocks 0) m m0]
    ring

/-- On any `OUTER_PROP` Base-10 template, the full run-slope sum in `ZMod 9` equals
`T.innerSlopeMod9` because both outer digits lie in `{0, 9}` (`≡ 0 mod 9`). -/
theorem KRunTemplate.IsOuterProp10.sum_slope_eq_innerSlopeMod9 {T : KRunTemplate}
    (hop : T.IsOuterProp10) :
    (∑ j : Fin T.k, (T.slope j : ZMod 9) * (T.runDigit j : ZMod 9)) = T.innerSlopeMod9 := by
  rcases hop with ⟨_, hk, hout⟩
  unfold KRunTemplate.innerSlopeMod9 KRunTemplate.innerSlopeNat
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j _ hj_not
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hj_not
  have hj_end : j = ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hk⟩ ∨
      j = ⟨T.k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk) (by decide)⟩ := by
    rcases hj_not with h0 | hk1
    · left; apply Fin.ext; change j.1 = 0; omega
    · right; apply Fin.ext; change j.1 = T.k - 1; have := j.2; omega
  rcases hj_end with rfl | rfl
  · rcases hout with ⟨h0, _⟩ | ⟨h9, _⟩
    · simp [h0]
    · simp [h9, nine_cast_zmod9]
  · rcases hout with ⟨_, h9⟩ | ⟨_, h0⟩
    · simp [h9, nine_cast_zmod9]
    · simp [h0]

/-- Affine mod-9 value formula (`m1-report.md` Proof of Theorem 3): for every `m ≥ m_0`,
`val_10(W_0(m)) ≡ S_9(W_0(m_0)) + μ * (m - m_0) (mod 9)`. -/
theorem outerProp10_evalNat_zmod9 {T : KRunTemplate}
    (hV : T.Valid) (hop : T.IsOuterProp10) {m : ℕ} (hm : T.m0 ≤ m) :
    (T.evalNat m : ZMod 9) =
      digitSumMod9 (T.evalWord T.m0) + T.innerSlopeMod9 * ((m - T.m0 : ℕ) : ZMod 9) := by
  unfold KRunTemplate.evalNat
  rw [hop.1, ofDigitsMSB_ten_zmod9]
  unfold KRunTemplate.evalWord KRunTemplate.toRawSegs
  rw [digitSumMod9_buildTemplateSegs T.k T.blocks T.runDigit T.slope T.offset T.m0 m hm
    (hV.2.2.2.2.2.1 T.m0 (le_refl _)) (hV.2.2.2.2.2.1 m hm),
    hop.sum_slope_eq_innerSlopeMod9]

/-! ## 3. Theorem 3 & Algebraic Corollaries -/

/-- **Theorem 3 Part B (`mod9_charge_quantization`, `m1-report.md` eq. (2)) — 100% UNCONDITIONAL**:
For EVERY valid closed Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`) periodic template of period `p ≥ 1`
and growth `Δ ≥ 1`,
`((2 : ZMod 9) ^ p - 1) * S_9(W_0(m_0)) = μ * Δ` in `ZMod 9`. -/
theorem mod9_charge_quantization {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ) :
    ((2 : ZMod 9) ^ p - 1) * digitSumMod9 (T.evalWord T.m0) =
      T.innerSlopeMod9 * (Δ : ZMod 9) := by
  have hcl0 := hCl.2.2 T.m0 (le_refl T.m0)
  rw [hop.1] at hcl0
  have hz := congrArg (fun n : ℕ => (n : ZMod 9)) hcl0
  rw [revAddStep_ten_iterate_zmod9, outerProp10_evalNat_zmod9 hV hop (le_refl T.m0),
    outerProp10_evalNat_zmod9 hV hop (by omega : T.m0 ≤ T.m0 + Δ)] at hz
  simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, Nat.add_sub_cancel_left] at hz
  linear_combination hz

/-- **Theorem 3 Part A (`mod9_slope_quantization`, `m1-report.md` eq. (2)) — 100% UNCONDITIONAL**:
For EVERY valid closed Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`) periodic template of period `p ≥ 1`
and growth `Δ ≥ 1`,
`((2 : ZMod 9) ^ p - 1) * μ = 0` in `ZMod 9`. -/
theorem mod9_slope_quantization {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ) :
    ((2 : ZMod 9) ^ p - 1) * T.innerSlopeMod9 = 0 := by
  have hcharge := mod9_charge_quantization hV hop hCl
  have hcl1 := hCl.2.2 (T.m0 + 1) (by omega)
  rw [hop.1] at hcl1
  have hz1 := congrArg (fun n : ℕ => (n : ZMod 9)) hcl1
  have hsub1 : T.m0 + 1 - T.m0 = 1 := by omega
  have hsub2 : T.m0 + 1 + Δ - T.m0 = 1 + Δ := by omega
  rw [revAddStep_ten_iterate_zmod9,
    outerProp10_evalNat_zmod9 hV hop (by omega : T.m0 ≤ T.m0 + 1),
    outerProp10_evalNat_zmod9 hV hop (by omega : T.m0 ≤ T.m0 + 1 + Δ),
    hsub1, hsub2, Nat.cast_one, Nat.cast_add, Nat.cast_one] at hz1
  linear_combination hz1 - hcharge

/-- Natural-number `% 9` formulation of Theorem 3 Part A (`mod9_slope_quantization_nat`):
`((2 ^ p - 1) * μ_nat) % 9 = 0`. -/
theorem mod9_slope_quantization_nat {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ) :
    ((2 ^ p - 1) * T.innerSlopeNat) % 9 = 0 := by
  have h1le : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hz := mod9_slope_quantization hV hop hCl
  unfold KRunTemplate.innerSlopeMod9 at hz
  have hcast : (((2 ^ p - 1) * T.innerSlopeNat : ℕ) : ZMod 9) = 0 := by
    rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    exact hz
  have hdvd : 9 ∣ (2 ^ p - 1) * T.innerSlopeNat :=
    (ZMod.natCast_eq_zero_iff _ 9).mp hcast
  exact Nat.mod_eq_zero_of_dvd hdvd

/-- Euler/order-6 periodicity in `ZMod 9`: `(2 : ZMod 9) ^ 6 = 1`. -/
theorem two_pow_six_zmod9 : (2 : ZMod 9) ^ 6 = 1 := by decide

/-- Whenever `p` is odd, `(2 : ZMod 9) ^ p - 1` is a unit in `ZMod 9`. -/
theorem two_pow_sub_one_isUnit_of_odd {p : ℕ} (hodd : Odd p) :
    IsUnit ((2 : ZMod 9) ^ p - 1) := by
  have hdiv : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hpow : (2 : ZMod 9) ^ p = (2 : ZMod 9) ^ (p % 6) := by
    conv_lhs => rw [hdiv]
    rw [pow_add, pow_mul, two_pow_six_zmod9, one_pow, one_mul]
  rw [hpow]
  rcases hodd with ⟨q, hq⟩
  have hmod_cases : p % 6 = 1 ∨ p % 6 = 3 ∨ p % 6 = 5 := by omega
  rcases hmod_cases with hr | hr | hr
  · rw [hr]
    exact ⟨⟨_, 1, by decide, by decide⟩, rfl⟩
  · rw [hr]
    exact ⟨⟨_, 4, by decide, by decide⟩, rfl⟩
  · rw [hr]
    exact ⟨⟨_, 7, by decide, by decide⟩, rfl⟩

/-- **Theorem 3 Corollary 1 (`mod9_inner_slope_zero_of_odd`)**:
For every odd period `p` (`e.g. p = 11`), every closed Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`)
template has `μ = 0` in `ZMod 9` (`T.innerSlopeNat % 9 = 0`). -/
theorem mod9_inner_slope_zero_of_odd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ) (hodd : Odd p) :
    T.innerSlopeMod9 = 0 ∧ T.innerSlopeNat % 9 = 0 := by
  have hu := two_pow_sub_one_isUnit_of_odd hodd
  have hmul := mod9_slope_quantization hV hop hCl
  have hz : T.innerSlopeMod9 = 0 := hu.mul_right_eq_zero.mp hmul
  have hdvd : 9 ∣ T.innerSlopeNat := (ZMod.natCast_eq_zero_iff _ 9).mp hz
  exact ⟨hz, Nat.mod_eq_zero_of_dvd hdvd⟩

/-- Whenever `6 ∣ p`, `(2 : ZMod 9) ^ p = 1`. -/
theorem two_pow_eq_one_of_six_dvd {p : ℕ} (h6 : 6 ∣ p) :
    (2 : ZMod 9) ^ p = 1 := by
  rcases h6 with ⟨q, rfl⟩
  rw [pow_mul, two_pow_six_zmod9, one_pow]

/-- **Theorem 3 Corollary 2a (`mod9_slope_mul_delta_zero_of_six_dvd`) — 100% UNCONDITIONAL**:
Whenever `6 ∣ p` (`p = 6, 12, 18, 24, ...`), `μ * Δ = 0` in `ZMod 9` (`(μ_nat * Δ) % 9 = 0`)
unconditionally, **independent of ALL finite blocks `A_0, ..., A_k`**! -/
theorem mod9_slope_mul_delta_zero_of_six_dvd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ) (h6 : 6 ∣ p) :
    T.innerSlopeMod9 * (Δ : ZMod 9) = 0 ∧ (T.innerSlopeNat * Δ) % 9 = 0 := by
  have hcharge := mod9_charge_quantization hV hop hCl
  rw [two_pow_eq_one_of_six_dvd h6, sub_self, zero_mul] at hcharge
  have hz : T.innerSlopeMod9 * (Δ : ZMod 9) = 0 := hcharge.symm
  have hcast : ((T.innerSlopeNat * Δ : ℕ) : ZMod 9) = 0 := by
    simpa [KRunTemplate.innerSlopeMod9, Nat.cast_mul] using hz
  exact ⟨hz, Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 9).mp hcast)⟩

/-- Helper: if `Nat.Coprime n 9`, then `(n : ZMod 9)` is a unit in `ZMod 9`. -/
theorem isUnit_zmod9_of_coprime {n : ℕ} (hcop : Nat.Coprime n 9) :
    IsUnit (n : ZMod 9) := by
  have hcast : (n : ZMod 9) = ((n % 9 : ℕ) : ZMod 9) := by
    have hdiv := (Nat.div_add_mod n 9).symm
    conv_lhs => rw [hdiv]
    simp [nine_cast_zmod9]
  rw [hcast]
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  have hcop_mod : Nat.gcd (n % 9) 9 = 1 := by
    rw [← Nat.gcd_rec 9 n, Nat.gcd_comm]
    exact hcop
  interval_cases hr : n % 9
  · simp at hcop_mod
  · exact ⟨⟨_, 1, by decide, by decide⟩, rfl⟩
  · exact ⟨⟨_, 5, by decide, by decide⟩, rfl⟩
  · simp at hcop_mod
  · exact ⟨⟨_, 7, by decide, by decide⟩, rfl⟩
  · exact ⟨⟨_, 2, by decide, by decide⟩, rfl⟩
  · simp at hcop_mod
  · exact ⟨⟨_, 4, by decide, by decide⟩, rfl⟩
  · exact ⟨⟨_, 8, by decide, by decide⟩, rfl⟩

/-- **Theorem 3 Corollary 2b (`three_run_central_digit_forced_extremal_of_six_dvd`)**:
For ANY valid closed 3-run (`T.k = 3`) Base-10 `OUTER_PROP` template at period `6 ∣ p` (`e.g. p = 12`
or `p = 24`) satisfying `Nat.Coprime (c_2 * Δ) 9`, the central run digit `d_0 := T.runDigit 1` is
forced into `{0, 9}` — **unconditionally eliminating all eight central digits
`d_0 ∈ {1, 2, 3, 4, 5, 6, 7, 8}` (including the period-2 `{3, 6}` firewall of Regime `(R1)`)
across ALL widths `|A_0|, |B_0|, |C_0|, |Z_0|`**! -/
theorem three_run_central_digit_forced_extremal_of_six_dvd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hCl : T.Closes p Δ)
    (hk3 : T.k = 3) (h6 : 6 ∣ p)
    (hcop : Nat.Coprime (T.slope ⟨1, by omega⟩ * Δ) 9) :
    let d0 := T.runDigit ⟨1, by omega⟩
    (d0 = 0 ∨ d0 = 9) ∧ d0 ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by
  intro d0
  have hzero := (mod9_slope_mul_delta_zero_of_six_dvd hV hop hCl h6).1
  have hinner_eq : T.innerSlopeNat = T.slope ⟨1, by omega⟩ * d0 := by
    unfold KRunTemplate.innerSlopeNat
    have hfilt : (Finset.univ.filter (fun j : Fin T.k => 0 < j.1 ∧ j.1 + 1 < T.k)) =
        {⟨1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
  have hmul_zmod : (((T.slope ⟨1, by omega⟩ * Δ : ℕ) : ZMod 9)) * (d0 : ZMod 9) = 0 := by
    unfold KRunTemplate.innerSlopeMod9 at hzero
    rw [hinner_eq] at hzero
    push_cast at hzero ⊢
    linear_combination hzero
  have hunit := isUnit_zmod9_of_coprime hcop
  have hd0_zmod : (d0 : ZMod 9) = 0 := hunit.mul_right_eq_zero.mp hmul_zmod
  have hdvd : 9 ∣ d0 := (ZMod.natCast_eq_zero_iff d0 9).mp hd0_zmod
  have hd0_lt : d0 < 10 := by
    have := hV.2.2.2.1 ⟨1, by omega⟩
    rw [hop.1] at this
    exact this
  have hd0_or : d0 = 0 ∨ d0 = 9 := by omega
  refine ⟨hd0_or, ?_⟩
  rcases hd0_or with h | h <;> simp [h]

/-! ## 4. Concrete Exterior Carry-Charge Verification on Base-10 `p = 11, 12` Streams -/

/-- Kernel verification of `verify_theorem3_mod9_quantization` (`m1_verify.py`):
- On the three original Base-10 `p = 12` streams (`0x5a9, 0x95a, 0xa95`), both `(2 : ZMod 9)^12 - 1`
  and the exterior carry charge vanish identically in `ZMod 9`;
- On the original Base-10 `p = 11` stream (`0x665`), `(2 : ZMod 9)^11 - 1 = 4` (a unit with
  inverse `7`) and the exterior carry charge equals `3` in `ZMod 9`.

The master theorem uses `outer_p11_unique` and `outer_p12_unique` to restrict outer hits to
the corresponding rotated inputs. This charge computation uses the unrotated masks. -/
theorem base10_p11_p12_stream_charges_verified :
    exteriorCarryChargeMod9 12 0x5a9 = 0 ∧
    exteriorCarryChargeMod9 12 0x95a = 0 ∧
    exteriorCarryChargeMod9 12 0xa95 = 0 ∧
    ((2 : ZMod 9) ^ 12 - 1) = 0 ∧
    exteriorCarryChargeMod9 11 0x665 = 3 ∧
    ((2 : ZMod 9) ^ 11 - 1) = 4 := by
  decide

end LychrelBase10NoGo
