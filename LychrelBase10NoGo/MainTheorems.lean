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
public import LychrelBase10NoGo.AllWidthObstruction
import Mathlib.Tactic.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Clean Statement-Layer Main Theorems (`LychrelBase10NoGo.MainTheorems`)

Provides pure term-mode, `termination_by`-free public definitions and statement-layer
theorems for the Palomar Comparator interface (`Challenge.lean` / `Solution.lean`),
exposing all main and supporting results across Lemma 2.1, Theorems 1–4, all-base
outer `(0, 0) / (b - 1, b - 1)` impossibility, all-time Lychrel induction, and the
three concrete positive calibration controls.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. All-Time Lychrel Induction & Lemma 2.1 -/

/-- All-Time Lychrel Induction Lemma: every valid closed `k`-run template avoiding palindromes
across `0 ≤ t < p` generates an infinite family of base-`b` Lychrel numbers for all `m ≥ m_0`. -/
theorem krun_template_all_lychrel {T : KRunTemplate} {p Δ : ℕ}
    (hL : T.IsLychrelTemplate p Δ) :
    ∀ m ≥ T.m0, IsLychrelNat T.b (T.evalNat m) :=
  KRunTemplate.all_lychrel hL

/-- Lemma 2.1 (Global Growth Identity): for every valid closed `k`-run periodic template `T`
of period `p ≥ 1` and shift `Δ ≥ 1`, the concrete step overflows `stepOverflow` stabilize for
all sufficiently large `m` to bits `lam t ≤ 1` summing to `(∑ c_j) * Δ ≥ k * Δ`. -/
theorem global_growth_identity_spec {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) :
    ∃ (lam : ℕ → ℕ) (M : ℕ),
      (∀ t < p, lam t ≤ 1) ∧
      (∑ t ∈ Finset.range p, lam t = (∑ j : Fin T.k, T.slope j) * Δ) ∧
      T.k * Δ ≤ ∑ t ∈ Finset.range p, lam t ∧
      (∀ m ≥ M, ∀ t < p,
        stepOverflow T.b ((revAddWord T.b)^[t] (T.evalWord m)) = lam t) := by
  rcases global_growth_identity hV hCl with ⟨h1, h2, h3, M, h4⟩
  exact ⟨T.overflowBit, M, h1, h2, h3, h4⟩

/-! ## 3. Theorem 1 (Even-Base Band Rigidity) -/

/-- Theorem 1 Part 1 (Even-Base Band Rigidity): in every even base `b ≥ 2` and every period
`p ≥ 1`, for any valid closed `k`-run template (arbitrary positive slopes, arbitrary block
widths), the outermost growing run pair `(u_t, v_t)` is locked across all phases `0 ≤ t ≤ p`
to either extremal `OUTER_PROP` (`{0, b - 1}`) or periodic `OUTER_SYM` under `symDigitMap b`. -/
theorem even_base_band_rigidity_fast {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b) :
    let u := T.outerFirstDigitFast
    let v := T.outerLastDigitFast
    (u p = u 0 ∧ v p = v 0) ∧
    (((∀ t ≤ p, (u t = 0 ∧ v t = T.b - 1) ∨ (u t = T.b - 1 ∧ v t = 0)) ∧ u 0 ≠ v 0) ∨
     (∃ d0 < T.b, (symDigitMap T.b)^[p] d0 = d0 ∧
       ∀ t ≤ p, u t = (symDigitMap T.b)^[t] d0 ∧
         v t = (symDigitMap T.b)^[t] d0 ∧ 2 * u t ≠ T.b - 1)) := by
  have huf : T.outerFirstDigitFast = T.outerFirstDigit := by
    funext t
    unfold KRunTemplate.outerFirstDigitFast KRunTemplate.outerFirstDigit KRunTemplate.canonSegs
    rw [symWordIterFast_eq, coalesceSegsB_eq]
  have hvf : T.outerLastDigitFast = T.outerLastDigit := by
    funext t
    unfold KRunTemplate.outerLastDigitFast KRunTemplate.outerLastDigit KRunTemplate.canonSegs
    rw [symWordIterFast_eq, coalesceSegsB_eq]
  dsimp only
  rw [huf, hvf]
  exact even_base_band_rigidity hV hCl heven

/-- Theorem 1 Base-10 Corollary: no valid Base-10 `k`-run template with non-extremal `PROP`
outer run digits (`u_0 + v_0 = 9`, `{u_0, v_0} ≠ {0, 9}`, i.e. `(1,8),(2,7),(3,6),(4,5)` and
reversals) closes at any period `p ≥ 1` and shift `Δ ≥ 1`. -/
theorem base10_non_extremal_prop_obstruction {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10)
    (hsum : T.runDigit ⟨0, hV.2.1⟩ +
      T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 9)
    (hne : ¬ ((T.runDigit ⟨0, hV.2.1⟩ = 0 ∧
                T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 9) ∨
              (T.runDigit ⟨0, hV.2.1⟩ = 9 ∧
                T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 0))) :
    ¬ T.Closes p Δ :=
  fun hCl => hne (base10_non_extremal_prop_impossible hV hb10 hCl hsum)

/-! ## 4. Theorem 2 (Space-Time SFT Period-8 Quantization) -/

private theorem overflowBit_eq_of_stab {T : KRunTemplate} {p Δ M : ℕ} {lam : ℕ → ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ)
    (hstab : ∀ m ≥ M, ∀ t < p,
      stepOverflow T.b ((revAddWord T.b)^[t] (T.evalWord m)) = lam t) :
    ∀ t < p, T.overflowBit t = lam t := by
  rcases (global_growth_identity hV hCl).2.2.2 with ⟨M₁, hM₁⟩
  intro t ht
  have h1 := hM₁ (max M M₁) (le_max_right M M₁) t ht
  have h2 := hstab (max M M₁) (le_max_left M M₁) t ht
  exact h1.symm.trans h2

/-- Theorem 2 Soundness (`(1, 0)^r`): every valid closed base-`b` `k`-run template of period
`2 * r` (`r ≥ 1`) whose concrete step overflows stabilize to `(1, 0)^r` induces an `r`-periodic
closed walk in the 3-column SFT `P2Edge b`. -/
theorem krun_alt10_induces_closed_p2_walk_spec {T : KRunTemplate} {r Δ M : ℕ}
    (hV : T.Valid) (hr : 1 ≤ r) (hCl : T.Closes (2 * r) Δ)
    (hov : ∀ m ≥ M, ∀ j < r,
      stepOverflow T.b ((revAddWord T.b)^[2 * j] (T.evalWord m)) = 1 ∧
      stepOverflow T.b ((revAddWord T.b)^[2 * j + 1] (T.evalWord m)) = 0) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk T.b r γ := by
  rcases (global_growth_identity hV hCl).2.2.2 with ⟨M₁, hM₁⟩
  apply krun_alt10_induces_closed_p2_walk hV hr hCl
  intro j hj
  have h0 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j) (by omega)
  have h1 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j + 1) (by omega)
  have hs := hov (max M M₁) (le_max_left M M₁) j hj
  exact ⟨h0.symm.trans hs.1, h1.symm.trans hs.2⟩

/-- Theorem 2 Soundness (`(0, 1)^r`): every valid closed base-`b` `k`-run template of period
`2 * r` (`r ≥ 1`) whose concrete step overflows stabilize to `(0, 1)^r` induces an `r`-periodic
closed walk in the 3-column SFT `P2Edge b`. -/
theorem krun_alt01_induces_closed_p2_walk_spec {T : KRunTemplate} {r Δ M : ℕ}
    (hV : T.Valid) (hr : 1 ≤ r) (hCl : T.Closes (2 * r) Δ)
    (hov : ∀ m ≥ M, ∀ j < r,
      stepOverflow T.b ((revAddWord T.b)^[2 * j] (T.evalWord m)) = 0 ∧
      stepOverflow T.b ((revAddWord T.b)^[2 * j + 1] (T.evalWord m)) = 1) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk T.b r γ := by
  rcases (global_growth_identity hV hCl).2.2.2 with ⟨M₁, hM₁⟩
  apply krun_alt01_induces_closed_p2_walk hV hr hCl
  intro j hj
  have h0 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j) (by omega)
  have h1 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j + 1) (by omega)
  have hs := hov (max M M₁) (le_max_left M M₁) j hj
  exact ⟨h0.symm.trans hs.1, h1.symm.trans hs.2⟩

/-- Theorem 2 Part 1 (Base-10 Period-8 Obstruction): no valid Base-10 `k`-run template of
period `2 * r` (`r ≥ 1`) with `¬ (4 ∣ r ∧ 8 ∣ 2 * r)` whose concrete step overflows stabilize
to `(1, 0)^r` or `(0, 1)^r` can close at any shift `Δ ≥ 1`. -/
theorem base10_alt01_eight_dvd_period_obstruction {T : KRunTemplate} {r Δ M : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hr : 1 ≤ r)
    (hndvd : ¬ (4 ∣ r ∧ 8 ∣ 2 * r))
    (hov : (∀ m ≥ M, ∀ j < r,
              stepOverflow 10 ((revAddWord 10)^[2 * j] (T.evalWord m)) = 1 ∧
              stepOverflow 10 ((revAddWord 10)^[2 * j + 1] (T.evalWord m)) = 0) ∨
           (∀ m ≥ M, ∀ j < r,
              stepOverflow 10 ((revAddWord 10)^[2 * j] (T.evalWord m)) = 0 ∧
              stepOverflow 10 ((revAddWord 10)^[2 * j + 1] (T.evalWord m)) = 1)) :
    ¬ T.Closes (2 * r) Δ := by
  intro hCl
  rcases (global_growth_identity hV hCl).2.2.2 with ⟨M₁, hM₁⟩
  apply hndvd
  apply base10_alt01_eight_dvd_period hV hb10 hr hCl
  rcases hov with h10 | h01
  · left
    intro j hj
    have h0 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j) (by omega)
    have h1 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j + 1) (by omega)
    rw [hb10] at h0 h1
    have hs := h10 (max M M₁) (le_max_left M M₁) j hj
    exact ⟨h0.symm.trans hs.1, h1.symm.trans hs.2⟩
  · right
    intro j hj
    have h0 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j) (by omega)
    have h1 := hM₁ (max M M₁) (le_max_right M M₁) (2 * j + 1) (by omega)
    rw [hb10] at h0 h1
    have hs := h01 (max M M₁) (le_max_left M M₁) j hj
    exact ⟨h0.symm.trans hs.1, h1.symm.trans hs.2⟩

/-! ## 5. Theorem 3 (Mod-9 Charge & Slope Quantization) -/

/-- Theorem 3 Part B (Mod-9 Charge Quantization Obstruction): no valid Base-10 `OUTER_PROP`
`k`-run (`k ≥ 2`) template violating `((2 : ZMod 9) ^ p - 1) * S_9(W_0(m_0)) = μ * Δ` closes
at period `p` and shift `Δ`. -/
theorem mod9_charge_quantization_obstruction {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10)
    (hne : ((2 : ZMod 9) ^ p - 1) * digitSumMod9 (T.evalWord T.m0) ≠
      T.innerSlopeMod9 * (Δ : ZMod 9)) :
    ¬ T.Closes p Δ :=
  fun hCl => hne (mod9_charge_quantization hV hop hCl)

/-- Theorem 3 Part A (Mod-9 Slope Quantization Obstruction): no valid Base-10 `OUTER_PROP`
`k`-run (`k ≥ 2`) template violating `((2 : ZMod 9) ^ p - 1) * μ = 0` (equivalently
`((2 ^ p - 1) * μ_nat) % 9 = 0`) closes at period `p` and shift `Δ`. -/
theorem mod9_slope_quantization_obstruction {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10)
    (hne : ((2 : ZMod 9) ^ p - 1) * T.innerSlopeMod9 ≠ 0 ∨
           ((2 ^ p - 1) * T.innerSlopeNat) % 9 ≠ 0) :
    ¬ T.Closes p Δ := by
  intro hCl
  rcases hne with h1 | h2
  · exact h1 (mod9_slope_quantization hV hop hCl)
  · exact h2 (mod9_slope_quantization_nat hV hop hCl)

/-- Theorem 3 Corollary 1 (Odd-Period Inner-Slope Obstruction): at any odd period `p`, no
valid Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`) template with `μ ≠ 0` in `ZMod 9` closes. -/
theorem mod9_inner_slope_nonzero_obstruction_of_odd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (hodd : Odd p)
    (hne : T.innerSlopeMod9 ≠ 0 ∨ T.innerSlopeNat % 9 ≠ 0) :
    ¬ T.Closes p Δ := by
  intro hCl
  have h := mod9_inner_slope_zero_of_odd hV hop hCl hodd
  rcases hne with h1 | h2
  · exact h1 h.1
  · exact h2 h.2

/-- Theorem 3 Corollary 2a (`6 ∣ p` Unconditional Block-Independent Obstruction): whenever
`6 ∣ p`, no valid Base-10 `OUTER_PROP` `k`-run (`k ≥ 2`) template with `μ * Δ ≠ 0` in
`ZMod 9` closes, regardless of all finite blocks `A_0, ..., A_k`. -/
theorem mod9_slope_mul_delta_nonzero_obstruction_of_six_dvd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10) (h6 : 6 ∣ p)
    (hne : T.innerSlopeMod9 * (Δ : ZMod 9) ≠ 0 ∨ (T.innerSlopeNat * Δ) % 9 ≠ 0) :
    ¬ T.Closes p Δ := by
  intro hCl
  have h := mod9_slope_mul_delta_zero_of_six_dvd hV hop hCl h6
  rcases hne with h1 | h2
  · exact h1 h.1
  · exact h2 h.2

/-- Theorem 3 Corollary 2b (3-Run Central Digit Elimination at `6 ∣ p`): for any valid 3-run
Base-10 `OUTER_PROP` template with `6 ∣ p`, `Nat.Coprime (c_2 * Δ) 9`, and central digit
`d_0 ∈ {1, 2, 3, 4, 5, 6, 7, 8}` (including the `{3, 6}` period-2 firewall), closure at
`(p, Δ)` is impossible across all finite block widths. -/
theorem three_run_central_digit_obstruction_of_six_dvd {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hop : T.IsOuterProp10)
    (hk3 : T.k = 3) (h6 : 6 ∣ p)
    (hcop : Nat.Coprime (T.slope ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.le_of_eq hk3.symm)⟩ * Δ) 9)
    (hmid : T.runDigit ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.le_of_eq hk3.symm)⟩ ∈
      ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ)) :
    ¬ T.Closes p Δ :=
  fun hCl => (three_run_central_digit_forced_extremal_of_six_dvd hV hop hCl hk3 h6 hcop).2 hmid

/-! ## 6. Theorem 4 (Carry-Transducer Theory & All-Width Base-10 Obstructions) -/

/-- Universal Base-10 Carry-Budget Obstruction (`2Λ ≤ p`): no valid Base-10 `k`-run template
with stabilized overflow count or total slope growth exceeding `p / 2` closes at `(p, Δ)`. -/
theorem base10_two_lambda_gt_period_obstruction {T : KRunTemplate} {p Δ M : ℕ} {lam : ℕ → ℕ}
    (hV : T.Valid) (hb10 : T.b = 10)
    (hstab : ∀ m ≥ M, ∀ t < p,
      stepOverflow 10 ((revAddWord 10)^[t] (T.evalWord m)) = lam t)
    (hgt : p < 2 * (∑ t ∈ Finset.range p, lam t) ∨
           p < 2 * ((∑ j : Fin T.k, T.slope j) * Δ)) :
    ¬ T.Closes p Δ := by
  intro hCl
  have hbud := base10_two_lambda_le_period hV hb10 hCl
  rcases hgt with h1 | h2
  · have heq : ∀ t ∈ Finset.range p, T.overflowBit t = lam t := by
      intro t ht
      exact overflowBit_eq_of_stab hV hCl (by rw [hb10]; exact hstab) t (Finset.mem_range.mp ht)
    have hsum : ∑ t ∈ Finset.range p, T.overflowBit t = ∑ t ∈ Finset.range p, lam t :=
      Finset.sum_congr rfl heq
    omega
  · have h2 := hbud.2
    rw [Nat.mul_assoc] at h2
    omega

/-- Theorem 4 Step 1 (Outer Carry-Transducer Rotation Soundness): in every even base `b ≥ 2`
and every period `p ≥ 1`, any valid closed `k`-run template whose concrete step overflows
stabilize to `lam` induces a non-empty `ValidOuterWalk` from `outerRootState` to
`isOuterAnyHit` on every cyclic rotation `rot < p` of `lam`. -/
theorem outer_rotation_soundness_spec {T : KRunTemplate} {p Δ M : ℕ} {lam : ℕ → ℕ}
    (hV : T.Valid) (hCl : T.Closes p Δ) (heven : Even T.b)
    (hstab : ∀ m ≥ M, ∀ t < p,
      stepOverflow T.b ((revAddWord T.b)^[t] (T.evalWord m)) = lam t)
    (rot : ℕ) (hrot : rot < p) :
    let ov := (List.range p).map (fun t => lam ((rot + t) % p) == 1)
    ∃ (cols : List (ℕ × ℕ)) (stEnd : TransducerState),
      cols ≠ [] ∧
      ValidOuterWalk T.b ov true (outerRootState ov) cols stEnd ∧
      isOuterAnyHit T.b ov stEnd = true := by
  have heq := overflowBit_eq_of_stab hV hCl hstab
  have hov_eq :
      (List.range p).map (fun t => T.overflowBit ((rot + t) % p) == 1) =
      (List.range p).map (fun t => lam ((rot + t) % p) == 1) := by
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [heq ((rot + i) % p) (Nat.mod_lt _ hCl.1)]
  dsimp only
  rw [← hov_eq]
  exact outer_rotation_soundness hV hCl heven rot hrot

/-- Theorem 4A (Unconditional 10-Period All-Width Base-10 No-Go): no valid Base-10 `k`-run
template of any positive slope vector and any finite block widths closes at any period
`p ∈ {1, 2, 3, 4, 5, 6, 7, 9, 10, 13}`. -/
theorem base10_no_krun_small_tree_periods_nogo {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10)
    (hp_set : p ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10, 13} : Finset ℕ)) :
    ¬ T.Closes p Δ :=
  fun hCl => base10_no_krun_small_tree_periods hV hb10 hCl hp_set

/-- Existence of the 29-column `p = 11` and 53-column `p = 12` Base-10 `OUTER_PROP` outer
transducer walks from `outerRootState` to `isOuterPropHit 10 = true`. -/
theorem base10_p11_p12_outer_witnesses_exist :
    (∃ cols11 stEnd11,
      cols11.length = 29 ∧
      ValidOuterWalk 10 base10P11Ov true (outerRootState base10P11Ov) cols11 stEnd11 ∧
      isOuterPropHit 10 base10P11Ov stEnd11.phases = true) ∧
    (∃ cols12 stEnd12,
      cols12.length = 53 ∧
      ValidOuterWalk 10 base10P12Ov true (outerRootState base10P12Ov) cols12 stEnd12 ∧
      isOuterPropHit 10 base10P12Ov stEnd12.phases = true) := by
  rcases base10_p11_p12_outer_witnesses_verified with ⟨⟨s11, h1, h2, h3⟩, ⟨s12, g1, g2, g3⟩⟩
  exact ⟨⟨_, s11, h1, h2, h3⟩, ⟨_, s12, g1, g2, g3⟩⟩

/-- At period 11 rotate the low-bit-first lists for `0x47/0x665` by 7 to obtain
`base10P11Ov/base10P11ABits` (`0x470/0x65c`). No `ValidJunctionWalk` of length ≥ 5
starts with flag `true` at `junctionRootState 10 base10P11Ov base10P11ABits 1`
with first pair `(9, 0)` forbidden. -/
theorem base10_p11_0x665_no_long_junction_walk {cols : List (ℕ × ℕ)} {stEnd : TransducerState}
    (hlen5 : 5 ≤ cols.length) :
    ¬ ValidJunctionWalk 10 base10P11Ov
        (9 * (if base10P11ABits.getLastD false then 1 else 0))
        (9 - 9 * (if base10P11ABits.getLastD false then 1 else 0))
        true (junctionRootState 10 base10P11Ov base10P11ABits 1) cols stEnd := by
  intro hwalk
  have htree := base10_p11_p12_junction_trees_verified.1.2
  have hlt := junctionTreeEndTrueFast10_no_long_walk
    (ovPre := [false,false,false,false,true,true,true,false,false,false])
    5 (by decide) htree hwalk
  omega

/-- At period 12 rotate the low-bit-first lists for `0x111` and `0x5a9, 0x95a, 0xa95`
by 9 to obtain `base10P12Ov` (`0x888`) and `aBits` (`0xd4a, 0xad4, 0x4ad` respectively).
No `ValidJunctionWalk` of length ≥ 4 starts with flag `true` at
`junctionRootState 10 base10P12Ov aBits 1` with first pair `(9, 0)`, `(9, 0)` or `(0, 9)`
forbidden, respectively. -/
theorem base10_p12_streams_no_long_junction_walk {aBits : List Bool}
    (haBits : aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool)))
    {cols : List (ℕ × ℕ)} {stEnd : TransducerState}
    (hlen4 : 4 ≤ cols.length) :
    ¬ ValidJunctionWalk 10 base10P12Ov
        (9 * (if aBits.getLastD false then 1 else 0))
        (9 - 9 * (if aBits.getLastD false then 1 else 0))
        true (junctionRootState 10 base10P12Ov aBits 1) cols stEnd := by
  intro hwalk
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

/-- Theorem 4 Master All-Width Base-10 `k`-Run No-Go (`1 ≤ p ≤ 15`). Assuming
`HighStateAutomatonCerts10Spec`, no valid Base-10 `k`-run template of arbitrary widths
closes at any period `p ≤ 15`. The proof uses `outer_p11_unique` and `outer_p12_unique`
to select the rotated streams for the buffer-one junction reductions and strict trees.
Only period 11 uses the buffer-two center reduction and `p11_center_empty`. -/
theorem base10_no_krun_template_le_15_nogo (hCert : HighStateAutomatonCerts10Spec)
    {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hp15 : p ≤ 15) :
    ¬ T.Closes p Δ :=
  fun hCl => base10_no_krun_template_le_15 hCert hV hb10 hCl hp15

/-! ## 7. Upgraded Concrete `ℕ` Positive Calibration Controls -/

private theorem evalSegs_digits_lt {b : ℕ} :
    ∀ {L : List Seg} {m : ℕ}, (∀ s ∈ L, s.digit < b) →
      ∀ d ∈ evalSegs L m, d < b
  | [], _, _, _, hd => by simp [evalSegs] at hd
  | s :: ss, m, hall, d, hd => by
    simp only [evalSegs, List.mem_append, Seg.eval, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | hd'
    · exact hall s (List.mem_cons_self ..)
    · exact evalSegs_digits_lt (fun x hx => hall x (List.mem_cons_of_mem s hx)) d hd'

private theorem evalSegs_not_pal_head {s : Seg} {ss : List Seg} {m : ℕ}
    {r : Seg} {rs : List Seg}
    (hrev : (s :: ss).reverse = r :: rs)
    (hs : 1 ≤ s.lenInt m) (hr : 1 ≤ r.lenInt m) (hne : s.digit ≠ r.digit) :
    (evalSegs (s :: ss) m).reverse ≠ evalSegs (s :: ss) m := by
  intro hpal
  have h1 : (evalSegs (s :: ss) m).head? = some s.digit := by
    obtain ⟨n, hn⟩ : ∃ n, (s.lenInt m).toNat = n + 1 := ⟨(s.lenInt m).toNat - 1, by omega⟩
    simp [evalSegs, Seg.eval, hn, List.replicate_succ]
  have h2 : (evalSegs (s :: ss) m).reverse.head? = some r.digit := by
    rw [evalSegs_reverse, hrev]
    obtain ⟨n, hn⟩ : ∃ n, (r.lenInt m).toNat = n + 1 := ⟨(r.lenInt m).toNat - 1, by omega⟩
    simp [evalSegs, Seg.eval, hn, List.replicate_succ]
  rw [hpal, h1] at h2
  exact hne (Option.some.inj h2)

private theorem evalSegs_not_pal_take2 {s : Seg} {ss : List Seg} {m : ℕ}
    {r1 r2 : Seg} {rs : List Seg}
    (hrev : (s :: ss).reverse = r1 :: r2 :: rs)
    (hs : s.lenInt m = 2) (hr1 : r1.lenInt m = 1) (hr2 : r2.lenInt m = 1)
    (hne : s.digit ≠ r2.digit) :
    (evalSegs (s :: ss) m).reverse ≠ evalSegs (s :: ss) m := by
  intro hpal
  have h1 : (evalSegs (s :: ss) m).take 2 = [s.digit, s.digit] := by
    simp [evalSegs, Seg.eval, hs]
  have h2 : (evalSegs (s :: ss) m).reverse.take 2 = [r1.digit, r2.digit] := by
    rw [evalSegs_reverse, hrev]
    simp [evalSegs, Seg.eval, hr1, hr2]
  rw [hpal, h1] at h2
  simp only [List.cons.injEq, and_true] at h2
  exact hne h2.2

private theorem duncanBase2Template_valid (m0 : ℕ) : (duncanBase2Template m0).Valid := by
  have hblk : ∀ i : Fin 3, ∀ d ∈ (duncanBase2Template m0).blocks i, d < 2 := by
    intro i; fin_cases i <;> dsimp [duncanBase2Template] <;> decide
  have hrd : ∀ j : Fin 2, (duncanBase2Template m0).runDigit j < 2 := by
    intro j; fin_cases j <;> dsimp [duncanBase2Template] <;> decide
  have hsl : ∀ j : Fin 2, 1 ≤ (duncanBase2Template m0).slope j := by
    intro j; fin_cases j <;> dsimp [duncanBase2Template] <;> decide
  refine ⟨by dsimp [duncanBase2Template]; decide, by dsimp [duncanBase2Template]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [duncanBase2Template]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF 2 (duncanBase2Template m0).blocks
      (duncanBase2Template m0).runDigit (duncanBase2Template m0).slope
      (duncanBase2Template m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (duncanBase2Template m0).evalWord m, d < 2 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((duncanBase2Template m0).evalWord m).head? = some 1 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, duncanBase2Template,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j <;> dsimp [duncanBase2Template] <;> decide
  · intro j; fin_cases j <;> dsimp [duncanBase2Template] <;> decide
  · intro i hi hzero
    have hi0 : i = 0 := by dsimp [duncanBase2Template] at hi; omega
    subst hi0
    simp [duncanBase2Template] at hzero

private theorem duncanBase2Template_canon (m0 : ℕ) :
    (duncanBase2Template m0).canonSegs = duncanBase2Segs := by
  unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs duncanBase2Segs duncanBase2Template
  dsimp only
  rw [← coalesceSegsB_eq, ← coalesceSegsB_eq]
  decide

private theorem duncanBase2_phase_words :
    symWordIter 2 0 duncanBase2Segs =
      [⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 0⟩] ∧
    symWordIter 2 1 duncanBase2Segs =
      [⟨1, 0, 2⟩, ⟨0, 1, -2⟩, ⟨1, 0, 1⟩, ⟨0, 0, 3⟩, ⟨1, 1, -2⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩] ∧
    symWordIter 2 2 duncanBase2Segs =
      [⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩] ∧
    symWordIter 2 3 duncanBase2Segs =
      [⟨1, 0, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, -1⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩] := by
  have hinit : duncanBase2Segs =
      coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
    (coalesceSegsB_eq _).symm
  rw [← symWordIterFast_eq, ← symWordIterFast_eq, ← symWordIterFast_eq, ← symWordIterFast_eq,
    hinit, ← eqSegList_iff, ← eqSegList_iff, ← eqSegList_iff, ← eqSegList_iff]
  decide

private theorem closes_of_symWordIter_shift
    {T : KRunTemplate} {p Δ : ℕ}
    (hV : T.Valid) (hp : 1 ≤ p) (hΔ : 1 ≤ Δ)
    (hsym : symWordIter T.b p T.canonSegs = shiftSegs T.canonSegs Δ)
    (hM : ∀ m ≥ T.m0,
      evalSegs (symWordIter T.b p T.canonSegs) m = (revAddWord T.b)^[p] (evalSegs T.canonSegs m))
    (hW : wordThresh T.toRawSegs ≤ T.m0) :
    T.Closes p Δ := by
  refine ⟨hp, hΔ, fun m hm => ?_⟩
  have hval := hV.2.2.2.2.2.2.1 m hm
  have hstep := revAddStep_iterate_ofDigitsMSB hV.1 hval p
  have hev_m : evalSegs T.canonSegs m = T.evalWord m :=
    (evalSegs_coalesceSegs hV.rawSegs_semiWF (le_trans hW hm)).2
  have hev_md : evalSegs T.canonSegs (m + Δ) = T.evalWord (m + Δ) :=
    (evalSegs_coalesceSegs hV.rawSegs_semiWF (le_trans hW (Nat.le_trans hm (Nat.le_add_right m Δ)))).2
  have hword : (revAddWord T.b)^[p] (T.evalWord m) = T.evalWord (m + Δ) := by
    have h := hM m hm
    rw [hsym, evalSegs_shiftSegs, hev_m, hev_md] at h
    exact h.symm
  unfold KRunTemplate.evalNat
  rw [hstep, hword]

private theorem not_pal_of_symWordIter
    {T : KRunTemplate} {t m : ℕ} {W : List Seg}
    (hV : T.Valid) (hm : T.m0 ≤ m)
    (hW : wordThresh T.toRawSegs ≤ T.m0)
    (hMt : evalSegs (symWordIter T.b t T.canonSegs) m = (revAddWord T.b)^[t] (evalSegs T.canonSegs m))
    (hsym : symWordIter T.b t T.canonSegs = W)
    (hnp : (evalSegs W m).reverse ≠ evalSegs W m) :
    ¬ IsPalindromeNat T.b ((revAddStep T.b)^[t] (T.evalNat m)) := by
  have hval := hV.2.2.2.2.2.2.1 m hm
  have hstep := revAddStep_iterate_ofDigitsMSB hV.1 hval t
  have hval_t := revAddWord_iterate_valid hV.1 hval t
  have hev_m : evalSegs T.canonSegs m = T.evalWord m :=
    (evalSegs_coalesceSegs hV.rawSegs_semiWF (le_trans hW hm)).2
  unfold KRunTemplate.evalNat
  rw [hstep, isPalindromeNat_ofDigitsMSB hV.1 hval_t]
  rw [hsym, hev_m] at hMt
  rw [← hMt]
  exact hnp

/-- Positive calibration control (Base-2 2-run Lychrel family): there exists `m_0` such that
`(10 1^m 01 0^m)_2` satisfies all three `KRunTemplate.IsLychrelTemplate 4 1` conditions
(`Valid`, `Closes 4 1`, and palindrome avoidance across `0 ≤ t < 4` for all `m ≥ m_0`). -/
theorem duncan_base2_tworun_lychrel :
    ∃ m0 : ℕ, (duncanBase2Template m0).IsLychrelTemplate 4 1 := by
  have hV0 := duncanBase2Template_valid 0
  have hcan0 : IsCanonicalWord 2 duncanBase2Segs := by
    rw [← duncanBase2Template_canon 0]
    exact hV0.canonSegs_canonical
  rcases (symWordIter_spec (b := 2) (by decide) 0 hcan0).2.2.2.2 with ⟨M0, hM0⟩
  rcases (symWordIter_spec (b := 2) (by decide) 1 hcan0).2.2.2.2 with ⟨M1, hM1⟩
  rcases (symWordIter_spec (b := 2) (by decide) 2 hcan0).2.2.2.2 with ⟨M2, hM2⟩
  rcases (symWordIter_spec (b := 2) (by decide) 3 hcan0).2.2.2.2 with ⟨M3, hM3⟩
  rcases (symWordIter_spec (b := 2) (by decide) 4 hcan0).2.2.2.2 with ⟨M4, hM4⟩
  obtain ⟨m0, h4le, hM0le, hM1le, hM2le, hM3le, hM4le, hWle⟩ :
      ∃ m0 : ℕ, 4 ≤ m0 ∧ M0 ≤ m0 ∧ M1 ≤ m0 ∧ M2 ≤ m0 ∧ M3 ≤ m0 ∧ M4 ≤ m0 ∧
        wordThresh (duncanBase2Template 0).toRawSegs ≤ m0 :=
    ⟨max 4 (max M0 (max M1 (max M2 (max M3 (max M4 (wordThresh (duncanBase2Template 0).toRawSegs)))))),
      le_max_left _ _,
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))),
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))),
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))⟩
  have hVm := duncanBase2Template_valid m0
  have hb : (duncanBase2Template m0).b = 2 := rfl
  have hm0 : (duncanBase2Template m0).m0 = m0 := rfl
  have hraw : (duncanBase2Template m0).toRawSegs = (duncanBase2Template 0).toRawSegs := rfl
  have hcanm : (duncanBase2Template m0).canonSegs = duncanBase2Segs := duncanBase2Template_canon m0
  have hW : wordThresh (duncanBase2Template m0).toRawSegs ≤ (duncanBase2Template m0).m0 := by
    rw [hraw, hm0]; exact hWle
  have hsym4 : symWordIter (duncanBase2Template m0).b 4 (duncanBase2Template m0).canonSegs =
      shiftSegs (duncanBase2Template m0).canonSegs 1 := by
    rw [hb, hcanm]; exact duncan_base2_tworun_verified
  have hM4' : ∀ m ≥ (duncanBase2Template m0).m0,
      evalSegs (symWordIter (duncanBase2Template m0).b 4 (duncanBase2Template m0).canonSegs) m =
        (revAddWord (duncanBase2Template m0).b)^[4] (evalSegs (duncanBase2Template m0).canonSegs m) := by
    intro m hm
    rw [hb, hcanm]
    exact (hM4 m (le_trans hM4le (hm0 ▸ hm))).1
  refine ⟨m0, hVm, closes_of_symWordIter_shift hVm (by decide) (by decide) hsym4 hM4' hW, ?_⟩
  intro m hm t ht
  have hm' : m0 ≤ m := hm0 ▸ hm
  have hph := duncanBase2_phase_words
  interval_cases t
  · exact not_pal_of_symWordIter
      (W := [⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 0⟩]) hVm hm hW
      (by rw [hb, hcanm]; exact (hM0 m (le_trans hM0le hm')).1)
      (by rw [hb, hcanm]; exact hph.1)
      (evalSegs_not_pal_head rfl (by simp [Seg.lenInt]) (by simp [Seg.lenInt]; omega) (by decide))
  · exact not_pal_of_symWordIter
      (W := [⟨1, 0, 2⟩, ⟨0, 1, -2⟩, ⟨1, 0, 1⟩, ⟨0, 0, 3⟩, ⟨1, 1, -2⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩]) hVm hm hW
      (by rw [hb, hcanm]; exact (hM1 m (le_trans hM1le hm')).1)
      (by rw [hb, hcanm]; exact hph.2.1)
      (evalSegs_not_pal_take2 rfl (by simp [Seg.lenInt]) (by simp [Seg.lenInt])
        (by simp [Seg.lenInt]) (by decide))
  · exact not_pal_of_symWordIter
      (W := [⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩, ⟨0, 1, 1⟩]) hVm hm hW
      (by rw [hb, hcanm]; exact (hM2 m (le_trans hM2le hm')).1)
      (by rw [hb, hcanm]; exact hph.2.2.1)
      (evalSegs_not_pal_head rfl (by simp [Seg.lenInt]) (by simp [Seg.lenInt]) (by decide))
  · exact not_pal_of_symWordIter
      (W := [⟨1, 0, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 0, 1⟩, ⟨1, 1, -1⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩]) hVm hm hW
      (by rw [hb, hcanm]; exact (hM3 m (le_trans hM3le hm')).1)
      (by rw [hb, hcanm]; exact hph.2.2.2)
      (evalSegs_not_pal_take2 rfl (by simp [Seg.lenInt]) (by simp [Seg.lenInt])
        (by simp [Seg.lenInt]) (by decide))

private theorem seal1996Base4Template_valid (m0 : ℕ) : (seal1996Base4Template m0).Valid := by
  have hblk : ∀ i : Fin 2, ∀ d ∈ (seal1996Base4Template m0).blocks i, d < 4 := by
    intro i; fin_cases i <;> dsimp [seal1996Base4Template] <;> decide
  have hrd : ∀ j : Fin 1, (seal1996Base4Template m0).runDigit j < 4 := by
    intro j; fin_cases j; dsimp [seal1996Base4Template]; decide
  have hsl : ∀ j : Fin 1, 1 ≤ (seal1996Base4Template m0).slope j := by
    intro j; fin_cases j; dsimp [seal1996Base4Template]; decide
  refine ⟨by dsimp [seal1996Base4Template]; decide, by dsimp [seal1996Base4Template]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [seal1996Base4Template]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 4) 1 (seal1996Base4Template m0).blocks
      (seal1996Base4Template m0).runDigit (seal1996Base4Template m0).slope
      (seal1996Base4Template m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (seal1996Base4Template m0).evalWord m, d < 4 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((seal1996Base4Template m0).evalWord m).head? = some 2 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, seal1996Base4Template,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j; dsimp [seal1996Base4Template]; decide
  · intro j; fin_cases j; dsimp [seal1996Base4Template]; decide
  · intro i hi _; dsimp [seal1996Base4Template] at hi; omega

private theorem seal1996Base4Template_canon (m0 : ℕ) :
    (seal1996Base4Template m0).canonSegs = seal1996Base4Segs := by
  unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs seal1996Base4Segs seal1996Base4Template
  dsimp only
  rw [← coalesceSegsB_eq, ← coalesceSegsB_eq]
  decide

/-- Positive calibration control (Seal 1996 Base-4 `CYCLE2` 1-run family): there exists `m_0`
such that `(21330102132 1^{m+5} 3213003312)_4` is valid and closes on `ℕ` in `p = 6` steps
with shift `Δ = 3`. -/
theorem seal_1996_base4_cycle2_closes :
    ∃ m0 : ℕ, (seal1996Base4Template m0).Valid ∧ (seal1996Base4Template m0).Closes 6 3 := by
  have hV0 := seal1996Base4Template_valid 0
  have hcan0 : IsCanonicalWord 4 seal1996Base4Segs := by
    rw [← seal1996Base4Template_canon 0]
    exact hV0.canonSegs_canonical
  rcases (symWordIter_spec (b := 4) (by decide) 6 hcan0).2.2.2.2 with ⟨M6, hM6⟩
  obtain ⟨m0, hM6le, hWle⟩ :
      ∃ m0 : ℕ, M6 ≤ m0 ∧ wordThresh (seal1996Base4Template 0).toRawSegs ≤ m0 :=
    ⟨max M6 (wordThresh (seal1996Base4Template 0).toRawSegs), le_max_left _ _, le_max_right _ _⟩
  have hVm := seal1996Base4Template_valid m0
  have hb : (seal1996Base4Template m0).b = 4 := rfl
  have hm0 : (seal1996Base4Template m0).m0 = m0 := rfl
  have hraw : (seal1996Base4Template m0).toRawSegs = (seal1996Base4Template 0).toRawSegs := rfl
  have hcanm : (seal1996Base4Template m0).canonSegs = seal1996Base4Segs := seal1996Base4Template_canon m0
  have hW : wordThresh (seal1996Base4Template m0).toRawSegs ≤ (seal1996Base4Template m0).m0 := by
    rw [hraw, hm0]; exact hWle
  have hsym : symWordIter (seal1996Base4Template m0).b 6 (seal1996Base4Template m0).canonSegs =
      shiftSegs (seal1996Base4Template m0).canonSegs 3 := by
    rw [hb, hcanm]; exact seal_1996_base4_cycle2_verified
  have hM : ∀ m ≥ (seal1996Base4Template m0).m0,
      evalSegs (symWordIter (seal1996Base4Template m0).b 6 (seal1996Base4Template m0).canonSegs) m =
        (revAddWord (seal1996Base4Template m0).b)^[6] (evalSegs (seal1996Base4Template m0).canonSegs m) := by
    intro m hm
    rw [hb, hcanm]
    exact (hM6 m (le_trans hM6le (hm0 ▸ hm))).1
  exact ⟨m0, hVm, closes_of_symWordIter_shift hVm (by decide) (by decide) hsym hM hW⟩

private theorem as4Base2FourRunTemplate_valid (m0 : ℕ) : (as4Base2FourRunTemplate m0).Valid := by
  have hblk : ∀ i : Fin 3, ∀ d ∈ (as4Base2FourRunTemplate m0).blocks i, d < 2 := by
    intro i; fin_cases i <;> dsimp [as4Base2FourRunTemplate] <;> decide
  have hrd : ∀ j : Fin 2, (as4Base2FourRunTemplate m0).runDigit j < 2 := by
    intro j; fin_cases j <;> dsimp [as4Base2FourRunTemplate] <;> decide
  have hsl : ∀ j : Fin 2, 1 ≤ (as4Base2FourRunTemplate m0).slope j := by
    intro j; fin_cases j <;> dsimp [as4Base2FourRunTemplate] <;> decide
  refine ⟨by dsimp [as4Base2FourRunTemplate]; decide, by dsimp [as4Base2FourRunTemplate]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; fin_cases j <;> simp [as4Base2FourRunTemplate] <;> omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 2) 2 (as4Base2FourRunTemplate m0).blocks
      (as4Base2FourRunTemplate m0).runDigit (as4Base2FourRunTemplate m0).slope
      (as4Base2FourRunTemplate m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (as4Base2FourRunTemplate m0).evalWord m, d < 2 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((as4Base2FourRunTemplate m0).evalWord m).head? = some 1 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, as4Base2FourRunTemplate,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j <;> dsimp [as4Base2FourRunTemplate] <;> decide
  · intro j; fin_cases j <;> dsimp [as4Base2FourRunTemplate] <;> decide
  · intro i hi hzero
    have hi0 : i = 0 := by dsimp [as4Base2FourRunTemplate] at hi; omega
    subst hi0
    simp [as4Base2FourRunTemplate] at hzero

private theorem as4Base2FourRunTemplate_canon (m0 : ℕ) :
    (as4Base2FourRunTemplate m0).canonSegs = as4Base2FourRunZeroDriftSegs := by
  unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs as4Base2FourRunZeroDriftSegs as4Base2FourRunTemplate
  dsimp only
  rw [← coalesceSegsB_eq, ← coalesceSegsB_eq]
  decide

/-- Positive calibration control (Base-2 zero-drift inner-shield family): there exists `m_0`
such that `(10 1^{m+1} 01000010111101 0^{m+2})_2` is valid and closes on `ℕ` in `p = 4` steps
with shift `Δ = 1`. -/
theorem as4_base2_fourrun_zerodrift_closes :
    ∃ m0 : ℕ, (as4Base2FourRunTemplate m0).Valid ∧ (as4Base2FourRunTemplate m0).Closes 4 1 := by
  have hV0 := as4Base2FourRunTemplate_valid 0
  have hcan0 : IsCanonicalWord 2 as4Base2FourRunZeroDriftSegs := by
    rw [← as4Base2FourRunTemplate_canon 0]
    exact hV0.canonSegs_canonical
  rcases (symWordIter_spec (b := 2) (by decide) 4 hcan0).2.2.2.2 with ⟨M4, hM4⟩
  obtain ⟨m0, hM4le, hWle⟩ :
      ∃ m0 : ℕ, M4 ≤ m0 ∧ wordThresh (as4Base2FourRunTemplate 0).toRawSegs ≤ m0 :=
    ⟨max M4 (wordThresh (as4Base2FourRunTemplate 0).toRawSegs), le_max_left _ _, le_max_right _ _⟩
  have hVm := as4Base2FourRunTemplate_valid m0
  have hb : (as4Base2FourRunTemplate m0).b = 2 := rfl
  have hm0 : (as4Base2FourRunTemplate m0).m0 = m0 := rfl
  have hraw : (as4Base2FourRunTemplate m0).toRawSegs = (as4Base2FourRunTemplate 0).toRawSegs := rfl
  have hcanm : (as4Base2FourRunTemplate m0).canonSegs = as4Base2FourRunZeroDriftSegs :=
    as4Base2FourRunTemplate_canon m0
  have hW : wordThresh (as4Base2FourRunTemplate m0).toRawSegs ≤ (as4Base2FourRunTemplate m0).m0 := by
    rw [hraw, hm0]; exact hWle
  have hsym : symWordIter (as4Base2FourRunTemplate m0).b 4 (as4Base2FourRunTemplate m0).canonSegs =
      shiftSegs (as4Base2FourRunTemplate m0).canonSegs 1 := by
    rw [hb, hcanm]; exact as4_base2_fourrun_zerodrift_verified
  have hM : ∀ m ≥ (as4Base2FourRunTemplate m0).m0,
      evalSegs (symWordIter (as4Base2FourRunTemplate m0).b 4 (as4Base2FourRunTemplate m0).canonSegs) m =
        (revAddWord (as4Base2FourRunTemplate m0).b)^[4] (evalSegs (as4Base2FourRunTemplate m0).canonSegs m) := by
    intro m hm
    rw [hb, hcanm]
    exact (hM4 m (le_trans hM4le (hm0 ▸ hm))).1
  exact ⟨m0, hVm, closes_of_symWordIter_shift hVm (by decide) (by decide) hsym hM hW⟩

end LychrelBase10NoGo
