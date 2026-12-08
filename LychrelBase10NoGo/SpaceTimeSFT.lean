/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo.Defs
public import LychrelBase10NoGo.BandRigidity
public import Mathlib.Tactic

/-!
# Theorem 2: Space-Time SFT Period-8 Quantization of `(01)^r` in Base 10 vs Base 6

Formalizes the exact 3-column unfolded digit-pair space-time Shift of Finite Type `P_0, P_1, P_2`
for alternating maximal-growth carry-bit profiles `λ = (1, 0)^r` and `(0, 1)^r` (`p = 2r`,
`2Λ = p`) from `m1-report.md` §2 Theorem 2 (`verify_theorem2_alt01_sft` in `m1_verify.py`) —
**without** assuming `OUTER_PROP` or symmetric pairwords.

Main unconditional theorems (valid for ALL `r ≥ 1`, ALL `k ≥ 1`, arbitrary positive slopes, and
arbitrary finite boundary/junction/center widths `|A_0|, ..., |A_k| ∈ ℕ`, zero `native_decide`):
1. **Space-Time Soundness (`krun_alt10_induces_closed_p2_walk`, `krun_alt01_induces_closed_p2_walk`)**:
   Every valid closed base-`b` (`b ≥ 2`) `k`-run periodic template of period `p = 2r` (`r ≥ 1`)
   realizing overflow pattern `(1, 0)^r` or `(0, 1)^r` induces a genuine `r`-periodic closed walk
   in the finite 3-column SFT `P2Edge b` (out of all `b^6` 3-column digit-pair tuples).
2. **Base-10 Unique 4-Cycle & Period-8 Quantization (`base10_alt01_sft_four_cycle`,
   `base10_alt01_eight_dvd_period`)**:
   Across all `10^6` 3-column tuples in Base 10, every closed walk in `P2Edge 10` collapses to the
   **unique simple directed 4-cycle**
   `((9,8),(3,2),(0,0)) → ((9,8),(3,3),(5,6)) → ((9,8),(4,4),(8,9)) → ((9,8),(7,6),(7,7)) → ...`
   (each vertex having out-degree 1 and in-degree 1 inside the pruned graph), forcing **`4 ∣ r`**
   and **`8 ∣ p`** — unconditionally eliminating `p = 2, 4, 6, 10, 12, 14, 18, 20, 22, ...` across
   all widths and all `k`-run templates!
3. **Base-6 All-`r` Fixed-Point Contrast (`base6_alt01_fixed_point_exists`,
   `base6_alt01_closed_walk_every_r`)**:
   In Base 6, `P2Edge 6` admits the explicit period-1 self-looping vertices
   `((5, 4), (2, 1), (2, 2))` and `((5, 4), (2, 1), (2, 3))`, proving that `(01)^r` / `(10)^r`
   survives at column depth 3 for **every** `r ≥ 1` (including the 3-column SFT graph at
   `p = 12, r = 6` where `4 ∤ 6`; this establishes graph-level survival in `P_2` rather than
   numerical template existence).
-/

@[expose] public section

namespace LychrelBase10NoGo

/-! ## 1. Exact 2-Phase Column Carry Transducer & 3-Column SFT `P_0, P_1, P_2` -/

/-- Executable 2-phase transition list matching `_step_2phase` in `m1_verify.py`. -/
def step2PhaseList (b : ℕ) (τIn : Tau2Phase) (hi0 lo0 : ℕ) : List ((ℕ × ℕ) × Tau2Phase) :=
  let s0 := hi0 + lo0
  let lo1 := (s0 + τIn.aEv) % b
  let naEv := (s0 + τIn.aEv) / b
  let hi1 := τIn.pEv
  let s1 := hi1 + lo1
  let lo2 := (s1 + τIn.aOd) % b
  let naOd := (s1 + τIn.aOd) / b
  ([0, 1] : List ℕ).flatMap fun ce =>
    if (s0 + ce) / b == τIn.cEv then
      let npEv := (s0 + ce) % b
      ([0, 1] : List ℕ).flatMap fun co =>
        if (s1 + co) / b == τIn.cOd then
          [(((s1 + co) % b, lo2), ⟨naEv, ce, npEv, naOd, co⟩)]
        else []
    else []

theorem mem_step2PhaseList_iff {b : ℕ} {τIn : Tau2Phase} {uCur uNxt : ℕ × ℕ} {τOut : Tau2Phase}
    (hu1 : uCur.1 < b) (hu2 : uCur.2 < b) :
    (uNxt, τOut) ∈ step2PhaseList b τIn uCur.1 uCur.2 ↔
      Step2PhaseRel b τIn uCur uNxt τOut := by
  unfold step2PhaseList Step2PhaseRel
  dsimp only
  constructor
  · intro hmem
    refine ⟨hu1, hu2, ?_⟩
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨ce, hce_or, hce_mem⟩
    have hce : ce ≤ 1 := by rcases hce_or with rfl | rfl <;> omega
    by_cases hc1 : (uCur.1 + uCur.2 + ce) / b == τIn.cEv
    · simp only [hc1, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hce_mem
      rcases hce_mem with ⟨co, hco_or, hco_mem⟩
      have hco : co ≤ 1 := by rcases hco_or with rfl | rfl <;> omega
      by_cases hc2 : (τIn.pEv + (uCur.1 + uCur.2 + τIn.aEv) % b + co) / b == τIn.cOd
      · simp only [hc2, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hco_mem
        exact ⟨ce, hce, co, hco, beq_iff_eq.mp hc1, beq_iff_eq.mp hc2, hco_mem.1, hco_mem.2⟩
      · simp [hc2] at hco_mem
    · simp [hc1] at hce_mem
  · rintro ⟨_, _, ce, hce, co, hco, hc1, hc2, rfl, rfl⟩
    have hce_mem : ce ∈ ([0, 1] : List ℕ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hce with rfl | rfl <;> simp
    have hco_mem : co ∈ ([0, 1] : List ℕ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hco with rfl | rfl <;> simp
    have hc1' : ((uCur.1 + uCur.2 + ce) / b == τIn.cEv) = true := beq_iff_eq.mpr hc1
    have hc2' : ((τIn.pEv + (uCur.1 + uCur.2 + τIn.aEv) % b + co) / b == τIn.cOd) = true :=
      beq_iff_eq.mpr hc2
    simp only [List.mem_flatMap]
    refine ⟨ce, hce_mem, ?_⟩
    simp only [hc1', ↓reduceIte, List.mem_flatMap]
    refine ⟨co, hco_mem, ?_⟩
    simp [hc2']

/-! ## 2. Unconditional Space-Time Soundness from Unfolded `KRunTemplate` -/

/-- Prefix carry entering LSB index `k` during `addLSBAux b as ds c₀`. -/
def carryAt (b : ℕ) (as ds : List ℕ) (c₀ k : ℕ) : ℕ :=
  (addLSBAux b (as.take k) (ds.take k) c₀).2

theorem carryAt_zero (b : ℕ) (as ds : List ℕ) (c₀ : ℕ) :
    carryAt b as ds c₀ 0 = c₀ := by
  simp [carryAt, addLSBAux]

theorem carryAt_length (b : ℕ) {as ds : List ℕ} (hlen : as.length = ds.length) (c₀ : ℕ) :
    carryAt b as ds c₀ as.length = (addLSBAux b as ds c₀).2 := by
  unfold carryAt
  rw [List.take_length, hlen, List.take_length]

theorem carryAt_le_one {b : ℕ} (hb : 0 < b) {as ds : List ℕ}
    (hlen : as.length = ds.length)
    (has : ∀ x ∈ as, x < b) (hds : ∀ y ∈ ds, y < b)
    {c₀ : ℕ} (hc₀ : c₀ ≤ 1) (k : ℕ) :
    carryAt b as ds c₀ k ≤ 1 := by
  unfold carryAt
  exact addLSBAux_carry_le hb (as.take k) (ds.take k) c₀ (by simp [hlen])
    (fun x hx => has x (List.mem_of_mem_take hx))
    (fun y hy => hds y (List.mem_of_mem_take hy)) hc₀

theorem getD_eq_getElem_of_lt {α : Type*} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

/-- Exact column-`k` digit and carry recurrence of `addLSBAux`. -/
theorem addLSBAux_column_spec (b : ℕ) {as ds : List ℕ} (hlen : as.length = ds.length)
    (c₀ : ℕ) {k : ℕ} (hk : k < as.length) :
    carryAt b as ds c₀ (k + 1) =
      (as[k]'hk + ds[k]'(by omega) + carryAt b as ds c₀ k) / b ∧
    ((addLSBAux b as ds c₀).1)[k]'(by rw [addLSBAux_length b as ds c₀ hlen]; exact hk) =
      (as[k]'hk + ds[k]'(by omega) + carryAt b as ds c₀ k) % b := by
  have hk_ds : k < ds.length := by omega
  have htake_as : as.take (k + 1) = as.take k ++ [as[k]'hk] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk]
    rfl
  have htake_ds : ds.take (k + 1) = ds.take k ++ [ds[k]'hk_ds] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk_ds]
    rfl
  have hlen_tk : (as.take k).length = (ds.take k).length := by simp [hlen]
  have h1 : carryAt b as ds c₀ (k + 1) =
      (as[k]'hk + ds[k]'hk_ds + carryAt b as ds c₀ k) / b := by
    unfold carryAt
    rw [htake_as, htake_ds, addLSBAux_append b (as.take k) (ds.take k) [as[k]'hk] [ds[k]'hk_ds]
      c₀ hlen_tk]
    simp [addLSBAux]
  refine ⟨h1, ?_⟩
  have has_sp : as = as.take k ++ (as[k]'hk :: as.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hds_sp : ds = ds.take k ++ (ds[k]'hk_ds :: ds.drop (k + 1)) := by
    rw [← List.drop_eq_getElem_cons hk_ds, List.take_append_drop]
  have hadd_sp : (addLSBAux b as ds c₀).1 =
      (addLSBAux b (as.take k) (ds.take k) c₀).1 ++
        (addLSBAux b (as[k]'hk :: as.drop (k + 1)) (ds[k]'hk_ds :: ds.drop (k + 1))
          (carryAt b as ds c₀ k)).1 := by
    conv_lhs => rw [has_sp, hds_sp]
    rw [addLSBAux_append b (as.take k) (ds.take k) _ _ c₀ hlen_tk]
    rfl
  have hr1_len : (addLSBAux b (as.take k) (ds.take k) c₀).1.length = k := by
    rw [addLSBAux_length b _ _ c₀ hlen_tk, List.length_take, min_eq_left (by omega)]
  have hr2_pos : 0 < (addLSBAux b (as[k]'hk :: as.drop (k + 1))
      (ds[k]'hk_ds :: ds.drop (k + 1)) (carryAt b as ds c₀ k)).1.length := by
    simp only [addLSBAux, List.length_cons]
    omega
  have hget := getElem_of_eq (i := k)
    (hx := by rw [addLSBAux_length b as ds c₀ hlen]; exact hk)
    (hy := by rw [List.length_append, hr1_len]; omega) hadd_sp
  rw [hget, List.getElem_append_right (by rw [hr1_len])]
  simp [hr1_len, addLSBAux]

/-- MSB carry leaving column `d` from the left during `revAddWord b W`. -/
def msbCarry (b : ℕ) (W : List ℕ) (d : ℕ) : ℕ :=
  carryAt b W.reverse W 0 (W.length - d)

theorem msbCarry_zero (b : ℕ) (W : List ℕ) :
    msbCarry b W 0 = stepOverflow b W := by
  unfold msbCarry stepOverflow
  simp only [Nat.sub_zero]
  have hlen : W.reverse.length = W.length := List.length_reverse
  rw [← hlen, carryAt_length b hlen 0]

theorem msbCarry_le_one {b : ℕ} (hb : 2 ≤ b) {W : List ℕ} (hW : ValidMSB b W) (d : ℕ) :
    msbCarry b W d ≤ 1 := by
  unfold msbCarry
  exact carryAt_le_one (by omega) List.length_reverse
    (fun x hx => hW.2.1 x (List.mem_reverse.mp hx)) hW.2.1 (by omega) _

/-- Column-`d` formulas for `revAddWord b W` under `stepOverflow b W = 0` vs `stepOverflow b W = 1`. -/
theorem revAddWord_column_laws {b : ℕ} (_hb : 2 ≤ b) {W : List ℕ} (_hW : ValidMSB b W)
    {d : ℕ} (hd : d < W.length) :
    let hi := W[d]'hd
    let lo := W.reverse[d]'(by simp [hd])
    let aIn := carryAt b W.reverse W 0 d
    let aOut := carryAt b W.reverse W 0 (d + 1)
    let cOut := msbCarry b W d
    let cIn := msbCarry b W (d + 1)
    let W' := revAddWord b W
    aOut = (hi + lo + aIn) / b ∧
    cOut = (hi + lo + cIn) / b ∧
    (stepOverflow b W = 0 →
      W'.length = W.length ∧
      ∃ h1 : d < W'.length, ∃ h2 : d < W'.reverse.length,
        W'[d]'h1 = (hi + lo + cIn) % b ∧
        W'.reverse[d]'h2 = (hi + lo + aIn) % b) ∧
    (stepOverflow b W = 1 →
      W'.length = W.length + 1 ∧
      W'.getD 0 0 = 1 ∧
      ∃ h1 : d + 1 < W'.length, ∃ h2 : d < W'.reverse.length,
        W'[d + 1]'h1 = (hi + lo + cIn) % b ∧
        W'.reverse[d]'h2 = (hi + lo + aIn) % b) := by
  intro hi lo aIn aOut cOut cIn W'
  have hlen_rev : W.reverse.length = W.length := List.length_reverse
  have hd_rev : d < W.reverse.length := by omega
  have hcol_lo := addLSBAux_column_spec b hlen_rev 0 hd_rev
  have hsum_comm : lo + hi = hi + lo := Nat.add_comm lo hi
  have haOut : aOut = (hi + lo + aIn) / b := by
    dsimp only [aOut, aIn, hi, lo]
    rw [hcol_lo.1, hsum_comm]
  let k := W.length - 1 - d
  have hk_rev : k < W.reverse.length := by omega
  have hcol_hi := addLSBAux_column_spec b hlen_rev 0 hk_rev
  have hk_succ : k + 1 = W.length - d := by omega
  have hk_eq1 : W.reverse[k]'hk_rev = hi := by
    dsimp only [hi, k]
    rw [List.getElem_reverse]
    congr 1; omega
  have hk_eq2 : W[k]'(by omega) = lo := by
    dsimp only [lo, k]
    rw [List.getElem_reverse]
  have hcOut : cOut = (hi + lo + cIn) / b := by
    dsimp only [cOut, cIn, msbCarry]
    have hsub : W.length - (d + 1) = k := by omega
    rw [← hk_succ, hsub, hcol_hi.1, hk_eq1, hk_eq2]
  have hr_len : (addLSBAux b W.reverse W 0).1.length = W.length := by
    rw [addLSBAux_length b W.reverse W 0 hlen_rev, hlen_rev]
  have hrev_d : ((addLSBAux b W.reverse W 0).1).reverse[d]'(by simp [hr_len, hd]) =
      (hi + lo + cIn) % b := by
    rw [List.getElem_reverse]
    have hidx : (addLSBAux b W.reverse W 0).1.length - 1 - d = k := by omega
    have hget : ((addLSBAux b W.reverse W 0).1)[(addLSBAux b W.reverse W 0).1.length - 1 - d]'(by omega) =
        ((addLSBAux b W.reverse W 0).1)[k]'(by omega) := by congr 1
    rw [hget, hcol_hi.2, hk_eq1, hk_eq2]
    dsimp only [cIn, msbCarry]
    have hsub : W.length - (d + 1) = k := by omega
    rw [hsub]
  have hlo_d : ((addLSBAux b W.reverse W 0).1)[d]'(by omega) = (hi + lo + aIn) % b := by
    rw [hcol_lo.2, hsum_comm]
  refine ⟨haOut, hcOut, ?_, ?_⟩
  · intro hov0
    have hw_eq : W' = ((addLSBAux b W.reverse W 0).1).reverse := by
      dsimp only [W', revAddWord, finishMSB]
      unfold stepOverflow at hov0
      rcases hr_pair : addLSBAux b W.reverse W 0 with ⟨sumLSB, c⟩
      rw [hr_pair] at hov0
      dsimp only at hov0 ⊢
      subst hov0; rfl
    have hlen' : W'.length = W.length := by rw [hw_eq, List.length_reverse, hr_len]
    refine ⟨hlen', ⟨by omega, by simp [hlen', hd], ?_, ?_⟩⟩
    · rw [getElem_of_eq (hy := by simp [hr_len, hd]) hw_eq, hrev_d]
    · have hw_rev : W'.reverse = (addLSBAux b W.reverse W 0).1 := by
        rw [hw_eq, List.reverse_reverse]
      rw [getElem_of_eq (hy := by omega) hw_rev, hlo_d]
  · intro hov1
    have hw_eq : W' = 1 :: ((addLSBAux b W.reverse W 0).1).reverse := by
      dsimp only [W', revAddWord, finishMSB]
      unfold stepOverflow at hov1
      rcases hr_pair : addLSBAux b W.reverse W 0 with ⟨sumLSB, c⟩
      rw [hr_pair] at hov1
      dsimp only at hov1 ⊢
      subst hov1; rfl
    have hlen' : W'.length = W.length + 1 := by
      rw [hw_eq, List.length_cons, List.length_reverse, hr_len]
    refine ⟨hlen', ?_, ⟨by omega, by simp [hlen']; omega, ?_, ?_⟩⟩
    · rw [hw_eq]; rfl
    · rw [getElem_of_eq (hy := by simp [hr_len, hd]) hw_eq]
      exact hrev_d
    · have hw_rev : W'.reverse = (addLSBAux b W.reverse W 0).1 ++ [1] := by
        rw [hw_eq, List.reverse_cons, List.reverse_reverse]
      rw [getElem_of_eq (hy := by simp [hr_len]; omega) hw_rev,
        List.getElem_append_left (by omega), hlo_d]

/-- Extract the 3-column digit-pair vertex `((X[0], X^R[0]), (X[1], X^R[1]), (X[2], X^R[2]))`. -/
def p2VertOfWord (X : List ℕ) : P2Vert :=
  ( (X.getD 0 0, X.reverse.getD 0 0),
    (X.getD 1 0, X.reverse.getD 1 0),
    (X.getD 2 0, X.reverse.getD 2 0) )

/-- Core 2-step block lemma: any `ValidMSB b` word `W` of length `≥ 4` with `stepOverflow b W = 1`
and `stepOverflow b (revAddWord b W) = 0` produces a valid `P2Edge b` transition on its outermost
3 column pairs! -/
theorem two_step_block_p2Edge {b : ℕ} (hb : 2 ≤ b) {W : List ℕ}
    (hW : ValidMSB b W) (hlen4 : 4 ≤ W.length)
    (hov0 : stepOverflow b W = 1)
    (hov1 : stepOverflow b (revAddWord b W) = 0) :
    P2Edge b (p2VertOfWord W) (p2VertOfWord (revAddWord b (revAddWord b W))) := by
  let W1 := revAddWord b W
  let W2 := revAddWord b W1
  have hW1 : ValidMSB b W1 := revAddWord_valid hb hW
  have hW2 : ValidMSB b W2 := revAddWord_valid hb hW1
  have hlen1 : W1.length = W.length + 1 :=
    ((revAddWord_column_laws hb hW (d := 0) (by omega)).2.2.2 hov0).1
  have hlen2 : W2.length = W1.length :=
    ((revAddWord_column_laws hb hW1 (d := 0) (by omega)).2.2.1 hov1).1
  let colPair := fun (X : List ℕ) (d : ℕ) => (X.getD d 0, X.reverse.getD d 0)
  let τ : ℕ → Tau2Phase := fun d =>
    if d = 0 then tau0Init
    else
      ⟨carryAt b W.reverse W 0 d,
       msbCarry b W d,
       W1.getD d 0,
       carryAt b W1.reverse W1 0 d,
       msbCarry b W1 d⟩
  have hstep_d : ∀ (d : ℕ), d < 3 →
      Step2PhaseRel b (τ d) (colPair W d) (colPair W2 d) (τ (d + 1)) := by
    intro d hd3
    have hd_W : d < W.length := by omega
    have hd_W1 : d < W1.length := by omega
    have hd_W2 : d < W2.length := by omega
    have hl0 := revAddWord_column_laws hb hW hd_W
    have hl1 := revAddWord_column_laws hb hW1 hd_W1
    have hev := hl0.2.2.2 hov0
    have hod := hl1.2.2.1 hov1
    rcases hev.2.2 with ⟨h1_ev, h2_ev, hW1_hi, hW1_lo⟩
    rcases hod.2 with ⟨h1_od, h2_od, hW2_hi, hW2_lo⟩
    have hgW_hi : W.getD d 0 = W[d]'hd_W := getD_eq_getElem_of_lt _ _ hd_W
    have hgW_lo : W.reverse.getD d 0 = W.reverse[d]'(by simp [hd_W]) :=
      getD_eq_getElem_of_lt _ _ (by simp [hd_W])
    have hgW2_hi : W2.getD d 0 = W2[d]'hd_W2 := getD_eq_getElem_of_lt _ _ hd_W2
    have hgW2_lo : W2.reverse.getD d 0 = W2.reverse[d]'(by simp [hd_W2]) :=
      getD_eq_getElem_of_lt _ _ (by simp [hd_W2])
    have hu1 : (colPair W d).1 < b := by
      dsimp only [colPair]; rw [hgW_hi]; exact hW.2.1 _ (List.getElem_mem _)
    have hu2 : (colPair W d).2 < b := by
      dsimp only [colPair]; rw [hgW_lo]
      exact hW.2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
    refine ⟨hu1, hu2, ?_⟩
    have haEv_eq : (τ d).aEv = carryAt b W.reverse W 0 d := by
      cases d with
      | zero => simp [τ, tau0Init, carryAt_zero]
      | succ d' => simp [τ]
    have hcEv_eq : (τ d).cEv = msbCarry b W d := by
      cases d with
      | zero => simp [τ, tau0Init, msbCarry_zero, hov0]
      | succ d' => simp [τ]
    have hpEv_eq : (τ d).pEv = W1[d]'hd_W1 := by
      cases d with
      | zero =>
        simp only [τ, ↓reduceIte, tau0Init]
        rw [← getD_eq_getElem_of_lt _ _ hd_W1]
        exact hev.2.1.symm
      | succ d' =>
        simp only [τ, Nat.succ_ne_zero, ↓reduceIte]
        exact getD_eq_getElem_of_lt _ _ hd_W1
    have haOd_eq : (τ d).aOd = carryAt b W1.reverse W1 0 d := by
      cases d with
      | zero => simp [τ, tau0Init, carryAt_zero]
      | succ d' => simp [τ]
    have hcOd_eq : (τ d).cOd = msbCarry b W1 d := by
      cases d with
      | zero =>
        simp only [τ, ↓reduceIte, tau0Init, msbCarry_zero]
        exact hov1.symm
      | succ d' => simp [τ]
    have hlo1 : (W[d]'hd_W + W.reverse[d]'(by simp [hd_W]) + (τ d).aEv) % b =
        W1.reverse[d]'(by simp [hd_W1]) := by
      rw [haEv_eq, ← hW1_lo]
    dsimp only [colPair]
    rw [hgW_hi, hgW_lo, hgW2_hi, hgW2_lo]
    refine ⟨msbCarry b W (d + 1), msbCarry_le_one hb hW (d + 1),
      msbCarry b W1 (d + 1), msbCarry_le_one hb hW1 (d + 1), ?_, ?_, ?_, ?_⟩
    · rw [hcEv_eq, hl0.2.1]
    · rw [hcOd_eq, hpEv_eq, hlo1, hl1.2.1]
    · rw [hpEv_eq, hlo1, haOd_eq, ← hW2_hi, ← hW2_lo]
    · have hτ_succ : τ (d + 1) =
          ⟨carryAt b W.reverse W 0 (d + 1),
           msbCarry b W (d + 1),
           W1.getD (d + 1) 0,
           carryAt b W1.reverse W1 0 (d + 1),
           msbCarry b W1 (d + 1)⟩ := by
        simp [τ]
      have hgW1_d1 : W1.getD (d + 1) 0 = W1[d + 1]'h1_ev := getD_eq_getElem_of_lt _ _ h1_ev
      rw [hτ_succ, hgW1_d1, haEv_eq, ← hl0.1, ← hW1_hi, hpEv_eq, ← hW1_lo, haOd_eq, ← hl1.1]
  have hmsb0 : 1 ≤ (p2VertOfWord W).1.1 := by
    unfold p2VertOfWord
    rcases hW with ⟨hne, _, hhead⟩
    cases hw : W with
    | nil => exact (hne hw).elim
    | cons a tl =>
      have : a ≠ 0 := fun h => hhead (by simp [hw, h])
      simp only [List.getD_cons_zero]
      omega
  have hmsb2 : 1 ≤ (p2VertOfWord W2).1.1 := by
    unfold p2VertOfWord
    rcases hW2 with ⟨hne, _, hhead⟩
    cases hw2 : W2 with
    | nil => exact (hne hw2).elim
    | cons a tl =>
      have : a ≠ 0 := fun h => hhead (by simp [hw2, h])
      simp only [List.getD_cons_zero]
      omega
  refine ⟨τ 2, ⟨τ 1, ⟨hmsb0, hmsb2, ?_⟩, ?_⟩, τ 3, ?_⟩
  · simpa [τ, p2VertOfWord, colPair] using hstep_d 0 (by decide)
  · simpa [p2VertOfWord, colPair] using hstep_d 1 (by decide)
  · simpa [p2VertOfWord, colPair] using hstep_d 2 (by decide)

/-- Helper converting a finite `2r`-step `ValidMSB b` trajectory (`length ≥ 4`, overflows `(1,0)^r`,
and matching outermost 3 columns at `0` and `2r`) into `IsClosedP2Walk b r`. -/
theorem trajectory_alt10_induces_closed_p2_walk {b r : ℕ} (hb : 2 ≤ b) (hr : 1 ≤ r)
    {W : ℕ → List ℕ}
    (hvalid : ∀ t ≤ 2 * r, ValidMSB b (W t) ∧ 4 ≤ (W t).length)
    (hstep : ∀ t < 2 * r, W (t + 1) = revAddWord b (W t))
    (hov : ∀ j < r, stepOverflow b (W (2 * j)) = 1 ∧ stepOverflow b (W (2 * j + 1)) = 0)
    (hclose_hi : (W (2 * r)).take 3 = (W 0).take 3)
    (hclose_lo : (W (2 * r)).reverse.take 3 = (W 0).reverse.take 3) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk b r γ := by
  have hget_take : ∀ {xs ys : List ℕ} (hte : xs.take 3 = ys.take 3)
      (hx : 4 ≤ xs.length) (hy : 4 ≤ ys.length) (d : ℕ) (hd : d < 3),
      xs.getD d 0 = ys.getD d 0 := by
    intro xs ys hte hx hy d hd
    have h1 : (xs.take 3)[d]'(by simp; omega) = (ys.take 3)[d]'(by simp; omega) :=
      getElem_of_eq hte
    simp only [List.getElem_take] at h1
    rw [getD_eq_getElem_of_lt _ _ (by omega), getD_eq_getElem_of_lt _ _ (by omega)]
    exact h1
  have hvert_close : p2VertOfWord (W (2 * r)) = p2VertOfWord (W 0) := by
    have h4_2r := (hvalid (2 * r) (le_refl _)).2
    have h4_0 := (hvalid 0 (by omega)).2
    unfold p2VertOfWord
    rw [hget_take hclose_hi h4_2r h4_0 0 (by decide),
        hget_take hclose_hi h4_2r h4_0 1 (by decide),
        hget_take hclose_hi h4_2r h4_0 2 (by decide),
        hget_take hclose_lo (by simp [h4_2r]) (by simp [h4_0]) 0 (by decide),
        hget_take hclose_lo (by simp [h4_2r]) (by simp [h4_0]) 1 (by decide),
        hget_take hclose_lo (by simp [h4_2r]) (by simp [h4_0]) 2 (by decide)]
  let γ : ℕ → P2Vert := fun j => p2VertOfWord (W (2 * (j % r)))
  refine ⟨γ, hr, ?_, ?_⟩
  · intro j
    dsimp only [γ]
    simp [Nat.add_mod_right]
  · intro j
    let q := j % r
    have hq : q < r := Nat.mod_lt j hr
    have hedge_q : P2Edge b (p2VertOfWord (W (2 * q))) (p2VertOfWord (W (2 * (q + 1)))) := by
      have h1 : W (2 * q + 1) = revAddWord b (W (2 * q)) := hstep (2 * q) (by omega)
      have h2 : W (2 * (q + 1)) = revAddWord b (W (2 * q + 1)) := by
        have hidx : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
        rw [hidx, hstep (2 * q + 1) (by omega)]
      have hp2 := two_step_block_p2Edge hb (hvalid (2 * q) (by omega)).1
        (hvalid (2 * q) (by omega)).2 (hov q hq).1 (by rw [← h1]; exact (hov q hq).2)
      rwa [← h1, ← h2] at hp2
    dsimp only [γ]
    by_cases hlast : q + 1 = r
    · have hmod_succ : (j + 1) % r = 0 := by
        have hdiv := (Nat.div_add_mod j r).symm
        have hj1 : j + 1 = r * (j / r + 1) := by
          have hmul : r * (j / r + 1) = r * (j / r) + r := by ring
          dsimp only [q] at hlast
          omega
        rw [hj1, Nat.mul_mod_right]
      have h2r : 2 * (q + 1) = 2 * r := by omega
      rw [h2r, hvert_close] at hedge_q
      simpa only [hmod_succ, Nat.mul_zero] using hedge_q
    · have hlt' : q + 1 < r := by omega
      have hmod_succ : (j + 1) % r = q + 1 := by
        have hdiv := (Nat.div_add_mod j r).symm
        have hj1 : j + 1 = (q + 1) + r * (j / r) := by dsimp only [q]; omega
        rw [hj1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
      simpa only [hmod_succ] using hedge_q

/-- **Space-Time Soundness for `(1, 0)^r` (`krun_alt10_induces_closed_p2_walk`)**:
Every valid closed base-`b` `k`-run (`k ≥ 1`) periodic template `T` of period `p = 2 * r` (`r ≥ 1`)
with overflow profile `(1, 0)^r` induces a closed walk of period `r` in `P2Edge T.b`. -/
theorem krun_alt10_induces_closed_p2_walk {T : KRunTemplate} {r Δ : ℕ}
    (hV : T.Valid) (hr : 1 ≤ r) (hCl : T.Closes (2 * r) Δ)
    (hov : ∀ j < r, T.overflowBit (2 * j) = 1 ∧ T.overflowBit (2 * j + 1) = 0) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk T.b r γ := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hglob := global_growth_identity hV hCl
  rcases hglob.2.2.2 with ⟨M_ov, hM_ov⟩
  let Wt := fun t => symWordIter T.b t T.canonSegs
  let Wmax := (Finset.range (2 * r + 1)).sup (fun t =>
    max (wordThresh (Wt t)) (wordThresh (Wt t).reverse))
  let M_iter := (Finset.range (2 * r + 1)).sup (fun t =>
    Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2)
  let m := max T.m0 (max M_ov (max (wordThresh T.toRawSegs) (max M_iter (Wmax + 6))))
  have hm0 : T.m0 ≤ m := le_max_left _ _
  have hm_ov : M_ov ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_raw : wordThresh T.toRawSegs ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm_big : Wmax + 6 ≤ m :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let Wseq := fun t => (revAddWord T.b)^[t] (T.evalWord m)
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm0
  have hm_iter : ∀ t ≤ 2 * r, evalSegs (Wt t) m = Wseq t := by
    intro t ht
    have ht_mem : t ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    have hle_M : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun s => Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2) ht_mem
    have hm_t : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ m :=
      le_trans hle_M (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hspec := Classical.choose_spec (symWordIter_spec hb t hcan0).2.2.2.2 m hm_t
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
    rw [hspec.1, hev]
  have hlen4 : ∀ t ≤ 2 * r, 4 ≤ (Wseq t).length := by
    intro t ht
    have ht_mem : t ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
    have hW_le : wordThresh (Wt t) ≤ Wmax :=
      le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) ht_mem)
    have hct := (symWordIter_spec hb t hcan0).1
    have hsl_t : 0 < totalSlope (Wt t) := by
      rw [(symWordIter_spec hb t hcan0).2.1]; exact hV.totalSlope_pos
    have hb1 := take_evalSegs_stabilizes_and_band (W := Wt t)
      (K := leadConstBound (Wt t)) (R := 4)
      hct.1 hsl_t (le_refl _) (by omega) (m₁ := m) (m₂ := m) (by omega) (by omega)
    rw [← hm_iter t ht]
    have := hb1.2.1; omega
  have hWp_eq : Wseq (2 * r) = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) :=
      hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
    apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m (2 * r)) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB hb hval_m (2 * r)]
    exact hCl.2.2 m hm0
  have h0_mem : 0 ∈ Finset.range (2 * r + 1) := Finset.mem_range.mpr (by omega)
  have hW0_hi : wordThresh T.canonSegs ≤ Wmax :=
    le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h0_mem)
  have hW0_lo : wordThresh T.canonSegs.reverse ≤ Wmax :=
    le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h0_mem)
  have hclose_hi : (Wseq (2 * r)).take 3 = (Wseq 0).take 3 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs)
      (K := leadConstBound T.canonSegs) (R := 4)
      hcan0.1 hV.totalSlope_pos (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m) (by omega) (by omega)).1
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    have h3 : ((T.evalWord (m + Δ)).take (leadConstBound T.canonSegs + 4)).take 3 =
        ((T.evalWord m).take (leadConstBound T.canonSegs + 4)).take 3 :=
      congrArg (List.take 3) hstab
    simp only [List.take_take] at h3
    have hmin : min 3 (leadConstBound T.canonSegs + 4) = 3 := by omega
    rw [hmin] at h3
    simpa [Wseq, hWp_eq] using h3
  have hclose_lo : (Wseq (2 * r)).reverse.take 3 = (Wseq 0).reverse.take 3 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := T.canonSegs.reverse)
      (K := leadConstBound T.canonSegs.reverse) (R := 4)
      (fun s hs => hcan0.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hV.totalSlope_pos) (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m) (by omega) (by omega)).1
    rw [← evalSegs_reverse, ← evalSegs_reverse] at hstab
    unfold KRunTemplate.canonSegs at hstab
    rw [(evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega : wordThresh T.toRawSegs ≤ m + Δ)).2,
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2] at hstab
    have h3 : ((T.evalWord (m + Δ)).reverse.take (leadConstBound T.canonSegs.reverse + 4)).take 3 =
        ((T.evalWord m).reverse.take (leadConstBound T.canonSegs.reverse + 4)).take 3 :=
      congrArg (List.take 3) hstab
    simp only [List.take_take] at h3
    have hmin : min 3 (leadConstBound T.canonSegs.reverse + 4) = 3 := by omega
    rw [hmin] at h3
    simpa [Wseq, hWp_eq] using h3
  exact trajectory_alt10_induces_closed_p2_walk hb hr
    (fun t ht => ⟨revAddWord_iterate_valid hb hval_m t, hlen4 t ht⟩)
    (fun t _ => Function.iterate_succ_apply' (revAddWord T.b) t (T.evalWord m))
    (fun j hj => ⟨(hM_ov m hm_ov (2 * j) (by omega)).trans (hov j hj).1,
                  (hM_ov m hm_ov (2 * j + 1) (by omega)).trans (hov j hj).2⟩)
    hclose_hi hclose_lo

/-- **Space-Time Soundness for `(0, 1)^r` (`krun_alt01_induces_closed_p2_walk`)**:
By phase-shifting `s ↦ s + 1` (`W'_s(m) := W_{s+1}(m)` for `0 ≤ s ≤ 2r`), every valid closed
base-`b` `k`-run (`k ≥ 1`) periodic template `T` of period `p = 2 * r` (`r ≥ 1`) with overflow
profile `(0, 1)^r` ALSO induces a closed walk of period `r` in `P2Edge T.b`! -/
theorem krun_alt01_induces_closed_p2_walk {T : KRunTemplate} {r Δ : ℕ}
    (hV : T.Valid) (hr : 1 ≤ r) (hCl : T.Closes (2 * r) Δ)
    (hov : ∀ j < r, T.overflowBit (2 * j) = 0 ∧ T.overflowBit (2 * j + 1) = 1) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk T.b r γ := by
  have hb : 2 ≤ T.b := hV.1
  have hcan0 : IsCanonicalWord T.b T.canonSegs := hV.canonSegs_canonical
  have hglob := global_growth_identity hV hCl
  rcases hglob.2.2.2 with ⟨M_ov, hM_ov⟩
  let Wt := fun t => symWordIter T.b t T.canonSegs
  let Wmax := (Finset.range (2 * r + 2)).sup (fun t =>
    max (wordThresh (Wt t)) (wordThresh (Wt t).reverse))
  let M_iter := (Finset.range (2 * r + 2)).sup (fun t =>
    Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2)
  let m := max T.m0 (max M_ov (max (wordThresh T.toRawSegs) (max M_iter (Wmax + 6))))
  have hm0 : T.m0 ≤ m := le_max_left _ _
  have hm_ov : M_ov ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_raw : wordThresh T.toRawSegs ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm_big : Wmax + 6 ≤ m :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let Wseq := fun s => (revAddWord T.b)^[s + 1] (T.evalWord m)
  have hval_m : ValidMSB T.b (T.evalWord m) := hV.2.2.2.2.2.2.1 m hm0
  have hm_iter : ∀ t ≤ 2 * r + 1,
      evalSegs (Wt t) m = (revAddWord T.b)^[t] (T.evalWord m) := by
    intro t ht
    have ht_mem : t ∈ Finset.range (2 * r + 2) := Finset.mem_range.mpr (by omega)
    have hle_M : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun s => Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2) ht_mem
    have hm_t : Classical.choose (symWordIter_spec hb t hcan0).2.2.2.2 ≤ m :=
      le_trans hle_M (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hspec := Classical.choose_spec (symWordIter_spec hb t hcan0).2.2.2.2 m hm_t
    have hev : evalSegs T.canonSegs m = T.evalWord m :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF hm_raw).2
    rw [hspec.1, hev]
  -- Also evaluate Wt 1 at m + Δ:
  have h1_mem : 1 ∈ Finset.range (2 * r + 2) := Finset.mem_range.mpr (by omega)
  have hm1_d : Classical.choose (symWordIter_spec hb 1 hcan0).2.2.2.2 ≤ m + Δ := by
    have hle_M : Classical.choose (symWordIter_spec hb 1 hcan0).2.2.2.2 ≤ M_iter :=
      Finset.le_sup (f := fun s => Classical.choose (symWordIter_spec hb s hcan0).2.2.2.2) h1_mem
    have hm_1 : M_iter ≤ m :=
      le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    omega
  have hm_iter1_d : evalSegs (Wt 1) (m + Δ) = revAddWord T.b (T.evalWord (m + Δ)) := by
    have hspec := Classical.choose_spec (symWordIter_spec hb 1 hcan0).2.2.2.2 (m + Δ) hm1_d
    have hev : evalSegs T.canonSegs (m + Δ) = T.evalWord (m + Δ) :=
      (evalSegs_coalesceSegs hV.rawSegs_semiWF (by omega)).2
    simpa [hev] using hspec.1
  have hlen4 : ∀ s ≤ 2 * r, 4 ≤ (Wseq s).length := by
    intro s hs
    have ht_mem : s + 1 ∈ Finset.range (2 * r + 2) := Finset.mem_range.mpr (by omega)
    have hW_le : wordThresh (Wt (s + 1)) ≤ Wmax :=
      le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun q => max (wordThresh (Wt q)) (wordThresh (Wt q).reverse)) ht_mem)
    have hct := (symWordIter_spec hb (s + 1) hcan0).1
    have hsl_t : 0 < totalSlope (Wt (s + 1)) := by
      rw [(symWordIter_spec hb (s + 1) hcan0).2.1]; exact hV.totalSlope_pos
    have hb1 := take_evalSegs_stabilizes_and_band (W := Wt (s + 1))
      (K := leadConstBound (Wt (s + 1))) (R := 4)
      hct.1 hsl_t (le_refl _) (by omega) (m₁ := m) (m₂ := m) (by omega) (by omega)
    dsimp only [Wseq]
    rw [← hm_iter (s + 1) (by omega)]
    have := hb1.2.1; omega
  have hWp_eq : (revAddWord T.b)^[2 * r] (T.evalWord m) = T.evalWord (m + Δ) := by
    have hval_d : ValidMSB T.b (T.evalWord (m + Δ)) :=
      hV.2.2.2.2.2.2.1 (m + Δ) (by omega)
    apply ofDigitsMSB_inj hb (revAddWord_iterate_valid hb hval_m (2 * r)) hval_d
    rw [← revAddStep_iterate_ofDigitsMSB hb hval_m (2 * r)]
    exact hCl.2.2 m hm0
  have hWseq_2r : Wseq (2 * r) = evalSegs (Wt 1) (m + Δ) := by
    dsimp only [Wseq]
    rw [Function.iterate_succ_apply', hWp_eq, hm_iter1_d]
  have hWseq_0 : Wseq 0 = evalSegs (Wt 1) m := by
    dsimp only [Wseq]
    exact (hm_iter 1 (by omega)).symm
  have hW1_hi : wordThresh (Wt 1) ≤ Wmax :=
    le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h1_mem)
  have hW1_lo : wordThresh (Wt 1).reverse ≤ Wmax :=
    le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun s => max (wordThresh (Wt s)) (wordThresh (Wt s).reverse)) h1_mem)
  have hcan1 := (symWordIter_spec hb 1 hcan0).1
  have hsl1 : 0 < totalSlope (Wt 1) := by
    rw [(symWordIter_spec hb 1 hcan0).2.1]; exact hV.totalSlope_pos
  have hclose_hi : (Wseq (2 * r)).take 3 = (Wseq 0).take 3 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := Wt 1)
      (K := leadConstBound (Wt 1)) (R := 4)
      hcan1.1 hsl1 (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m) (by omega) (by omega)).1
    have h3 := congrArg (List.take 3) hstab
    simp only [List.take_take] at h3
    have hmin : min 3 (leadConstBound (Wt 1) + 4) = 3 := by omega
    rw [hmin, ← hWseq_2r, ← hWseq_0] at h3
    exact h3
  have hclose_lo : (Wseq (2 * r)).reverse.take 3 = (Wseq 0).reverse.take 3 := by
    have hstab := (take_evalSegs_stabilizes_and_band (W := (Wt 1).reverse)
      (K := leadConstBound (Wt 1).reverse) (R := 4)
      (fun s hs => hcan1.1 s (List.mem_reverse.mp hs))
      (by rw [totalSlope_reverse]; exact hsl1) (le_refl _) (by omega)
      (m₁ := m + Δ) (m₂ := m) (by omega) (by omega)).1
    rw [← evalSegs_reverse, ← evalSegs_reverse, ← hWseq_2r, ← hWseq_0] at hstab
    have h3 := congrArg (List.take 3) hstab
    simp only [List.take_take] at h3
    have hmin : min 3 (leadConstBound (Wt 1).reverse + 4) = 3 := by omega
    rw [hmin] at h3
    exact h3
  -- Check overflow of Wseq s = W_{s+1}: for s = 2j, s + 1 = 2j + 1 -> ov = 1;
  -- for s = 2j + 1 < 2r - 1, s + 1 = 2(j+1) -> ov = 0;
  -- for s = 2r - 1, W_{2r} = T.evalWord (m + Δ) -> ov = T.overflowBit 0 = 0!
  have hov_shifted : ∀ j < r,
      stepOverflow T.b (Wseq (2 * j)) = 1 ∧ stepOverflow T.b (Wseq (2 * j + 1)) = 0 := by
    intro j hj
    refine ⟨(hM_ov m hm_ov (2 * j + 1) (by omega)).trans (hov j hj).2, ?_⟩
    by_cases hj_last : j + 1 = r
    · have hidx : 2 * j + 1 + 1 = 2 * r := by omega
      dsimp only [Wseq]
      rw [hidx, hWp_eq]
      have hov0_d := hM_ov (m + Δ) (by omega) 0 (by omega)
      simpa using hov0_d.trans (hov 0 hr).1
    · have hj1 : j + 1 < r := by omega
      have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      dsimp only [Wseq]
      rw [hidx]
      exact (hM_ov m hm_ov (2 * (j + 1)) (by omega)).trans (hov (j + 1) hj1).1
  exact trajectory_alt10_induces_closed_p2_walk hb hr
    (fun s hs => ⟨revAddWord_iterate_valid hb hval_m (s + 1), hlen4 s hs⟩)
    (fun s _ => Function.iterate_succ_apply' (revAddWord T.b) (s + 1) (T.evalWord m))
    hov_shifted hclose_hi hclose_lo

/-! ## 3. Condensation Lyapunov Ranks & Unconditional Base-10 Unique 4-Cycle -/

/-- Universal Lyapunov rank lemma on periodic closed walks: if `rk (γ j) ≤ rk (γ (j + 1))` at every
step of an `r`-periodic walk (`1 ≤ r`), then `rk` is constant along the entire walk! -/
theorem closed_walk_rank_const {V : Type} (rk : V → ℕ) {r : ℕ} (hr : 1 ≤ r)
    {γ : ℕ → V} (hper : ∀ j, γ (j + r) = γ j)
    (hmono : ∀ j, rk (γ j) ≤ rk (γ (j + 1))) :
    ∀ j, rk (γ j) = rk (γ (j + 1)) := by
  intro j
  have hchain : ∀ k, rk (γ (j + 1)) ≤ rk (γ (j + 1 + k)) := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact le_trans ih (hmono (j + 1 + k))
  have hret : rk (γ (j + 1)) ≤ rk (γ j) := by
    have h1 := hchain (r - 1)
    have hidx : j + 1 + (r - 1) = j + r := by omega
    rw [hidx, hper j] at h1
    exact h1
  exact Nat.le_antisymm (hmono j) hret

def eqTau2Phase (x y : Tau2Phase) : Bool :=
  Nat.beq x.aEv y.aEv && Nat.beq x.cEv y.cEv && Nat.beq x.pEv y.pEv &&
  Nat.beq x.aOd y.aOd && Nat.beq x.cOd y.cOd

theorem eqTau2Phase_iff {x y : Tau2Phase} : eqTau2Phase x y = true ↔ x = y := by
  unfold eqTau2Phase
  rcases x with ⟨xa, xc, xp, xao, xco⟩
  rcases y with ⟨ya, yc, yp, yao, yco⟩
  simp only [Bool.and_eq_true, Nat.beq_eq, Tau2Phase.mk.injEq]
  tauto

def fastDiv10SFT (x : ℕ) : ℕ := if Nat.ble 10 x then 1 else 0
def fastMod10SFT (x : ℕ) : ℕ := if Nat.ble 10 x then x - 10 else x

theorem fastDivMod10SFT_eq {x : ℕ} (hx : x < 20) :
    fastDiv10SFT x = x / 10 ∧ fastMod10SFT x = x % 10 := by
  unfold fastDiv10SFT fastMod10SFT
  by_cases h10 : 10 ≤ x
  · have hb : Nat.ble 10 x = true := Nat.ble_eq.mpr h10
    simp only [hb, ↓reduceIte]
    omega
  · have hb : Nat.ble 10 x = false := by
      cases h : Nat.ble 10 x
      · rfl
      · exact absurd (Nat.ble_eq.mp h) h10
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    omega

def step2PhaseFast10 (τIn : Tau2Phase) (hi0 lo0 : ℕ) : List ((ℕ × ℕ) × Tau2Phase) :=
  let s0 := hi0 + lo0
  let lo1 := fastMod10SFT (s0 + τIn.aEv)
  let naEv := fastDiv10SFT (s0 + τIn.aEv)
  let s1 := τIn.pEv + lo1
  let lo2 := fastMod10SFT (s1 + τIn.aOd)
  let naOd := fastDiv10SFT (s1 + τIn.aOd)
  ([0, 1] : List ℕ).flatMap fun ce =>
    if Nat.beq (fastDiv10SFT (s0 + ce)) τIn.cEv then
      let npEv := fastMod10SFT (s0 + ce)
      ([0, 1] : List ℕ).flatMap fun co =>
        if Nat.beq (fastDiv10SFT (s1 + co)) τIn.cOd then
          [(((fastMod10SFT (s1 + co)), lo2), ⟨naEv, ce, npEv, naOd, co⟩)]
        else []
    else []

theorem mem_step2PhaseFast10_of_rel {τIn : Tau2Phase} {uCur uNxt : ℕ × ℕ} {τOut : Tau2Phase}
    (hτ : τIn.aEv ≤ 1 ∧ τIn.pEv < 10 ∧ τIn.aOd ≤ 1)
    (hrel : Step2PhaseRel 10 τIn uCur uNxt τOut) :
    (uNxt, τOut) ∈ step2PhaseFast10 τIn uCur.1 uCur.2 := by
  rcases hrel with ⟨hu1, hu2, ce, hce, co, hco, hc1, hc2, rfl, rfl⟩
  have hs0_a : uCur.1 + uCur.2 + τIn.aEv < 20 := by omega
  have hs0_c : uCur.1 + uCur.2 + ce < 20 := by omega
  have hlo1_lt : (uCur.1 + uCur.2 + τIn.aEv) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hs1_a : τIn.pEv + (uCur.1 + uCur.2 + τIn.aEv) % 10 + τIn.aOd < 20 := by omega
  have hs1_c : τIn.pEv + (uCur.1 + uCur.2 + τIn.aEv) % 10 + co < 20 := by omega
  have hd0a := fastDivMod10SFT_eq hs0_a
  have hd0c := fastDivMod10SFT_eq hs0_c
  have hd1a := fastDivMod10SFT_eq hs1_a
  have hd1c := fastDivMod10SFT_eq hs1_c
  unfold step2PhaseFast10
  dsimp only
  rw [hd0a.1, hd0a.2, hd1a.1, hd1a.2]
  have hce_mem : ce ∈ ([0, 1] : List ℕ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hce with rfl | rfl <;> simp
  have hco_mem : co ∈ ([0, 1] : List ℕ) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hco with rfl | rfl <;> simp
  simp only [List.mem_flatMap]
  refine ⟨ce, hce_mem, ?_⟩
  rw [hd0c.1, hd0c.2]
  have hc1_b : Nat.beq ((uCur.1 + uCur.2 + ce) / 10) τIn.cEv = true := Nat.beq_eq.mpr hc1
  simp only [hc1_b, ↓reduceIte, List.mem_flatMap]
  refine ⟨co, hco_mem, ?_⟩
  rw [hd1c.1, hd1c.2]
  have hc2_b : Nat.beq ((τIn.pEv + (uCur.1 + uCur.2 + τIn.aEv) % 10 + co) / 10) τIn.cOd = true :=
    Nat.beq_eq.mpr hc2
  simp [hc2_b]

/-- Condensation Lyapunov rank `rkP0 : P0Vert → ℕ` (`≤ 5`) on Base-10 `P_0`. -/
def rk0Table : List (List ℕ) :=
  [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, 5, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 5, 5, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 5, 5, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 5, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 4, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 3, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 3, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0] ]

def rkP0 (u : P0Vert) : ℕ :=
  (rk0Table.getD u.1 []).getD u.2 0

def coreP0Edges : List (P0Vert × P0Vert × Tau2Phase) :=
  [ ((9, 8), (9, 8), ⟨1, 0, 7, 0, 1⟩),
    ((9, 8), (9, 8), ⟨1, 1, 8, 0, 1⟩),
    ((9, 9), (9, 9), ⟨1, 0, 8, 0, 0⟩),
    ((9, 9), (9, 9), ⟨1, 1, 9, 0, 0⟩) ]

def memCoreP0 (e : P0Vert × P0Vert × Tau2Phase) : Bool :=
  coreP0Edges.any fun c =>
    eqPairNat e.1 c.1 && eqPairNat e.2.1 c.2.1 && eqTau2Phase e.2.2 c.2.2

/-- Condensation Lyapunov rank `rkP1 : P1Vert → ℕ` (`≤ 7`) on Base-10 `P_1` over `coreP0Edges`. -/
def rk1Table98 : List (List ℕ) :=
  [ [6, 0, 0, 0, 0, 0, 0, 0, 0, 7],
    [6, 5, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 4, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 3, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 3, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 4, 3, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ]

def rk1Table99 : List (List ℕ) :=
  [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 1] ]

def rkP1 (u : P1Vert) : ℕ :=
  let tbl := if Nat.beq u.1.2 8 then rk1Table98 else rk1Table99
  (tbl.getD u.2.1 []).getD u.2.2 0

def coreP1EdgesA : List (P1Vert × P1Vert × Tau2Phase) :=
  [ (((9, 8), (2, 1)), ((9, 8), (2, 1)), ⟨0, 0, 3, 1, 1⟩),
    (((9, 8), (2, 1)), ((9, 8), (2, 1)), ⟨0, 1, 4, 1, 1⟩),
    (((9, 8), (2, 2)), ((9, 8), (2, 2)), ⟨0, 0, 4, 1, 0⟩),
    (((9, 8), (2, 2)), ((9, 8), (3, 2)), ⟨0, 0, 4, 1, 1⟩),
    (((9, 8), (2, 2)), ((9, 8), (2, 2)), ⟨0, 1, 5, 1, 0⟩),
    (((9, 8), (2, 2)), ((9, 8), (3, 2)), ⟨0, 1, 5, 1, 1⟩),
    (((9, 8), (3, 2)), ((9, 8), (3, 3)), ⟨0, 0, 5, 1, 0⟩),
    (((9, 8), (3, 2)), ((9, 8), (3, 3)), ⟨0, 1, 6, 1, 0⟩) ]

def coreP1EdgesB : List (P1Vert × P1Vert × Tau2Phase) :=
  [ (((9, 8), (3, 3)), ((9, 8), (4, 4)), ⟨0, 0, 6, 1, 0⟩),
    (((9, 8), (3, 3)), ((9, 8), (4, 4)), ⟨0, 1, 7, 1, 0⟩),
    (((9, 8), (4, 4)), ((9, 8), (7, 6)), ⟨0, 0, 8, 1, 1⟩),
    (((9, 8), (4, 4)), ((9, 8), (7, 6)), ⟨0, 1, 9, 1, 1⟩),
    (((9, 8), (7, 6)), ((9, 8), (2, 2)), ⟨1, 0, 3, 1, 0⟩),
    (((9, 8), (7, 6)), ((9, 8), (3, 2)), ⟨1, 0, 3, 1, 1⟩),
    (((9, 8), (7, 6)), ((9, 8), (2, 2)), ⟨1, 1, 4, 1, 0⟩),
    (((9, 8), (7, 6)), ((9, 8), (3, 2)), ⟨1, 1, 4, 1, 1⟩) ]

def eqP1Edge (e c : P1Vert × P1Vert × Tau2Phase) : Bool :=
  eqPairNat e.1.1 c.1.1 && eqPairNat e.1.2 c.1.2 &&
  eqPairNat e.2.1.1 c.2.1.1 && eqPairNat e.2.1.2 c.2.1.2 &&
  eqTau2Phase e.2.2 c.2.2

def memCoreP1 (e : P1Vert × P1Vert × Tau2Phase) : Bool :=
  coreP1EdgesA.any (eqP1Edge e) || coreP1EdgesB.any (eqP1Edge e)

/-- Condensation Lyapunov rank `rkP2 : P2Vert → ℕ` (`≤ 11`) on Base-10 `P_2` over `coreP1Edges`. -/
def rk2Tables : List (List (List ℕ)) :=
  [ -- u1 = (2, 1)
    [ [2, 2, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 2, 2, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ],
    -- u1 = (2, 2)
    [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 3, 3, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 3, 4, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 4, 5, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 5, 5, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 5, 8],
      [7, 0, 0, 0, 0, 0, 0, 0, 0, 8] ],
    -- u1 = (3, 2)
    [ [6, 10, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 10, 10, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 10, 10, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 10, 10, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 10, 8, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 8, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ],
    -- u1 = (3, 3)
    [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 7, 11, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 11, 11, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 11, 11],
      [11, 0, 0, 0, 0, 0, 0, 0, 0, 11] ],
    -- u1 = (4, 4)
    [ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 1, 6],
      [8, 0, 0, 0, 0, 0, 0, 0, 0, 7] ],
    -- u1 = (7, 6)
    [ [1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
      [0, 1, 1, 0, 0, 0, 0, 0, 0, 0],
      [0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
      [0, 0, 0, 2, 2, 0, 0, 0, 0, 0],
      [0, 0, 0, 0, 2, 2, 0, 0, 0, 0],
      [0, 0, 0, 0, 0, 2, 2, 0, 0, 0],
      [0, 0, 0, 0, 0, 0, 2, 7, 0, 0],
      [0, 0, 0, 0, 0, 0, 0, 6, 9, 0],
      [0, 0, 0, 0, 0, 0, 0, 0, 9, 9],
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 9] ] ]

def u1Index (u1 : ℕ × ℕ) : ℕ :=
  if eqPairNat u1 (2, 1) then 0
  else if eqPairNat u1 (2, 2) then 1
  else if eqPairNat u1 (3, 2) then 2
  else if eqPairNat u1 (3, 3) then 3
  else if eqPairNat u1 (4, 4) then 4
  else 5

def rkP2 (u : P2Vert) : ℕ :=
  ((rk2Tables.getD (u1Index u.2.1) []).getD u.2.2.1 []).getD u.2.2.2 0

def eqP2Vert (u v : P2Vert) : Bool :=
  Nat.beq u.1.1 v.1.1 && Nat.beq u.1.2 v.1.2 &&
  Nat.beq u.2.1.1 v.2.1.1 && Nat.beq u.2.1.2 v.2.1.2 &&
  Nat.beq u.2.2.1 v.2.2.1 && Nat.beq u.2.2.2 v.2.2.2

theorem eqP2Vert_iff {u v : P2Vert} : eqP2Vert u v = true ↔ u = v := by
  unfold eqP2Vert
  simp only [Bool.and_eq_true, Nat.beq_eq]
  rcases u with ⟨⟨u0a, u0b⟩, ⟨u1a, u1b⟩, ⟨u2a, u2b⟩⟩
  rcases v with ⟨⟨v0a, v0b⟩, ⟨v1a, v1b⟩, ⟨v2a, v2b⟩⟩
  simp only [Prod.mk.injEq]
  tauto

def isFourCycleStep (u v : P2Vert) : Bool :=
  (eqP2Vert u base10SFTCycle0 && eqP2Vert v base10SFTCycle1) ||
  (eqP2Vert u base10SFTCycle1 && eqP2Vert v base10SFTCycle2) ||
  (eqP2Vert u base10SFTCycle2 && eqP2Vert v base10SFTCycle3) ||
  (eqP2Vert u base10SFTCycle3 && eqP2Vert v base10SFTCycle0)

/-- Depth-`≤ 10` pure-kernel Lyapunov rank verification across all 3 columns (`P_0, P_1, P_2`). -/
def checkP0Lyapunov : Bool :=
  (List.range 9).all fun hIdx =>
    let hi0 := hIdx + 1
    (List.range 10).all fun lo0 =>
      let u := (hi0, lo0)
      (step2PhaseFast10 tau0Init hi0 lo0).all fun (v, τ1) =>
        if Nat.ble 1 v.1 then
          Nat.ble (rkP0 u) (rkP0 v) &&
          (if Nat.beq (rkP0 u) (rkP0 v) then memCoreP0 (u, v, τ1) else true)
        else true

def checkP1Lyapunov : Bool :=
  coreP0Edges.all fun (u0, v0, τ1) =>
    (List.range 10).all fun hi1 =>
      (List.range 10).all fun lo1 =>
        let u := (u0, (hi1, lo1))
        (step2PhaseFast10 τ1 hi1 lo1).all fun (v1, τ2) =>
          let v := (v0, v1)
          Nat.ble (rkP1 u) (rkP1 v) &&
          (if Nat.beq (rkP1 u) (rkP1 v) then memCoreP1 (u, v, τ2) else true)

def checkP2EdgeProp (e : P1Vert × P1Vert × Tau2Phase) : Bool :=
  (List.range 10).all fun hi2 =>
    (List.range 10).all fun lo2 =>
      let u : P2Vert := (e.1.1, e.1.2, (hi2, lo2))
      (step2PhaseFast10 e.2.2 hi2 lo2).all fun p =>
        let v : P2Vert := (e.2.1.1, e.2.1.2, p.1)
        Nat.ble (rkP2 u) (rkP2 v) &&
        (if Nat.beq (rkP2 u) (rkP2 v) then isFourCycleStep u v else true)

def checkP2Chunk (edges : List (P1Vert × P1Vert × Tau2Phase)) : Bool :=
  edges.all checkP2EdgeProp

theorem base10_p0_p1_lyapunov_verified :
    checkP0Lyapunov = true ∧ checkP1Lyapunov = true := by
  decide

theorem base10_p2_lyapunov_verified :
    checkP2Chunk coreP1EdgesA = true ∧ checkP2Chunk coreP1EdgesB = true := by
  decide

theorem eqPairNat_iff {p q : ℕ × ℕ} : eqPairNat p q = true ↔ p = q := by
  unfold eqPairNat
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp [Bool.and_eq_true, Nat.beq_eq]

/-- Decidable 3-column edge checker `hasP2EdgeBool b u v` using `step2PhaseList`. -/
def hasP2EdgeBool (b : ℕ) (u v : P2Vert) : Bool :=
  Nat.ble 1 u.1.1 && Nat.ble 1 v.1.1 &&
  Nat.ble (u.1.1 + 1) b && Nat.ble (u.1.2 + 1) b &&
  Nat.ble (u.2.1.1 + 1) b && Nat.ble (u.2.1.2 + 1) b &&
  Nat.ble (u.2.2.1 + 1) b && Nat.ble (u.2.2.2 + 1) b &&
  (step2PhaseList b tau0Init u.1.1 u.1.2).any fun (v0, τ1) =>
    eqPairNat v0 v.1 &&
    (step2PhaseList b τ1 u.2.1.1 u.2.1.2).any fun (v1, τ2) =>
      eqPairNat v1 v.2.1 &&
      (step2PhaseList b τ2 u.2.2.1 u.2.2.2).any fun (v2, _) =>
        eqPairNat v2 v.2.2

theorem p2Edge_of_hasP2EdgeBool {b : ℕ} {u v : P2Vert}
    (h : hasP2EdgeBool b u v = true) : P2Edge b u v := by
  unfold hasP2EdgeBool at h
  simp only [Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, eqPairNat_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hu0a, hv0a⟩, hu0_lt⟩, hu0b_lt⟩, hu1a_lt⟩, hu1b_lt⟩, hu2a_lt⟩, hu2b_lt⟩,
    ⟨v0, τ1⟩, hm0, rfl, ⟨v1, τ2⟩, hm1, rfl, ⟨v2, τ3⟩, hm2, rfl⟩
  have hs0 := (mem_step2PhaseList_iff (uCur := u.1) hu0_lt hu0b_lt).mp hm0
  have hs1 := (mem_step2PhaseList_iff (uCur := u.2.1) hu1a_lt hu1b_lt).mp hm1
  have hs2 := (mem_step2PhaseList_iff (uCur := u.2.2) hu2a_lt hu2b_lt).mp hm2
  exact ⟨τ2, ⟨τ1, ⟨hu0a, hv0a, hs0⟩, hs1⟩, τ3, hs2⟩

/-- Also verify constructively that all 4 directed edges of the Base-10 4-cycle genuinely belong to
`P2Edge 10`! -/
theorem base10_four_cycle_edges_exist :
    P2Edge 10 base10SFTCycle0 base10SFTCycle1 ∧
    P2Edge 10 base10SFTCycle1 base10SFTCycle2 ∧
    P2Edge 10 base10SFTCycle2 base10SFTCycle3 ∧
    P2Edge 10 base10SFTCycle3 base10SFTCycle0 :=
  ⟨p2Edge_of_hasP2EdgeBool (by decide),
   p2Edge_of_hasP2EdgeBool (by decide),
   p2Edge_of_hasP2EdgeBool (by decide),
   p2Edge_of_hasP2EdgeBool (by decide)⟩

theorem coreP0Edges_tau_bounds_bool :
    (coreP0Edges.all fun e =>
      Nat.ble e.2.2.aEv 1 && Nat.ble (e.2.2.pEv + 1) 10 && Nat.ble e.2.2.aOd 1) = true := by
  decide

theorem coreP1Edges_tau_bounds_bool :
    (coreP1EdgesA.all fun e =>
      Nat.ble e.2.2.aEv 1 && Nat.ble (e.2.2.pEv + 1) 10 && Nat.ble e.2.2.aOd 1) = true ∧
    (coreP1EdgesB.all fun e =>
      Nat.ble e.2.2.aEv 1 && Nat.ble (e.2.2.pEv + 1) 10 && Nat.ble e.2.2.aOd 1) = true := by
  decide

theorem mem_coreP0Edges_bounds {e : P0Vert × P0Vert × Tau2Phase} (hm : e ∈ coreP0Edges) :
    e.2.2.aEv ≤ 1 ∧ e.2.2.pEv < 10 ∧ e.2.2.aOd ≤ 1 := by
  have h := List.all_eq_true.mp coreP0Edges_tau_bounds_bool e hm
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem mem_coreP1Edges_bounds {e : P1Vert × P1Vert × Tau2Phase}
    (hm : e ∈ coreP1EdgesA ∨ e ∈ coreP1EdgesB) :
    e.2.2.aEv ≤ 1 ∧ e.2.2.pEv < 10 ∧ e.2.2.aOd ≤ 1 := by
  rcases hm with hmA | hmB
  · have h := List.all_eq_true.mp coreP1Edges_tau_bounds_bool.1 e hmA
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · have h := List.all_eq_true.mp coreP1Edges_tau_bounds_bool.2 e hmB
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

theorem p0_lyapunov_step {u v : P0Vert} {τ1 : Tau2Phase} (h : P0Edge 10 u v τ1) :
    rkP0 u ≤ rkP0 v ∧ (rkP0 u = rkP0 v → (u, v, τ1) ∈ coreP0Edges) := by
  rcases h with ⟨hu1_ge, hv1_ge, hs0⟩
  have hm0 := mem_step2PhaseFast10_of_rel (by decide) hs0
  have hchk0 := base10_p0_p1_lyapunov_verified.1
  unfold checkP0Lyapunov at hchk0
  have h1 := List.all_eq_true.mp hchk0 (u.1 - 1) (List.mem_range.mpr (by have := hs0.1; omega))
  have hsub : u.1 - 1 + 1 = u.1 := by omega
  dsimp only at h1
  rw [hsub] at h1
  have h2 := List.all_eq_true.mp h1 u.2 (List.mem_range.mpr hs0.2.1)
  have h3 := List.all_eq_true.mp h2 (v, τ1) hm0
  have hv_b : Nat.ble 1 v.1 = true := Nat.ble_eq.mpr hv1_ge
  simp only [Prod.mk.eta, hv_b, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at h3
  refine ⟨h3.1, fun heq => ?_⟩
  have hb_eq : Nat.beq (rkP0 u) (rkP0 v) = true := Nat.beq_eq.mpr heq
  have hm_core := h3.2
  rw [hb_eq] at hm_core
  simp only [↓reduceIte, memCoreP0, List.any_eq_true, Bool.and_eq_true,
    eqPairNat_iff, eqTau2Phase_iff] at hm_core
  rcases hm_core with ⟨c, hc_mem, ⟨h1c, h2c⟩, h3c⟩
  have hce : (u, v, τ1) = c := by
    rcases c with ⟨c1, c2, c3⟩
    exact Prod.ext h1c (Prod.ext h2c h3c)
  exact hce ▸ hc_mem

theorem p1_lyapunov_step {u1 v1 : P1Vert} {τ1 τ2 : Tau2Phase}
    (hm0 : (u1.1, v1.1, τ1) ∈ coreP0Edges)
    (hs1 : Step2PhaseRel 10 τ1 u1.2 v1.2 τ2) :
    rkP1 u1 ≤ rkP1 v1 ∧
    (rkP1 u1 = rkP1 v1 → (u1, v1, τ2) ∈ coreP1EdgesA ∨ (u1, v1, τ2) ∈ coreP1EdgesB) := by
  have hτ1_bd := mem_coreP0Edges_bounds hm0
  have hm1 := mem_step2PhaseFast10_of_rel hτ1_bd hs1
  have hchk1 := base10_p0_p1_lyapunov_verified.2
  unfold checkP1Lyapunov at hchk1
  have h1 := List.all_eq_true.mp hchk1 _ hm0
  have h2 := List.all_eq_true.mp h1 u1.2.1 (List.mem_range.mpr hs1.1)
  have h3 := List.all_eq_true.mp h2 u1.2.2 (List.mem_range.mpr hs1.2.1)
  have h4 := List.all_eq_true.mp h3 (v1.2, τ2) hm1
  simp only [Prod.mk.eta, Bool.and_eq_true, Nat.ble_eq] at h4
  refine ⟨h4.1, fun heq => ?_⟩
  have hb_eq : Nat.beq (rkP1 u1) (rkP1 v1) = true := Nat.beq_eq.mpr heq
  have hm_core := h4.2
  rw [hb_eq] at hm_core
  simp only [↓reduceIte, memCoreP1, Bool.or_eq_true, List.any_eq_true] at hm_core
  have heq_p1 : ∀ x y, eqP1Edge x y = true → x = y := by
    rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩, xt⟩ ⟨⟨a1, a2⟩, ⟨b1, b2⟩, at_⟩ h
    simp only [eqP1Edge, Bool.and_eq_true, eqPairNat_iff, eqTau2Phase_iff] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  rcases hm_core with ⟨c, hc, he⟩ | ⟨c, hc, he⟩
  · exact Or.inl ((heq_p1 _ _ he) ▸ hc)
  · exact Or.inr ((heq_p1 _ _ he) ▸ hc)

theorem p2_lyapunov_step {u v : P2Vert} {τ2 τ3 : Tau2Phase}
    (hm1 : ((u.1, u.2.1), (v.1, v.2.1), τ2) ∈ coreP1EdgesA ∨
           ((u.1, u.2.1), (v.1, v.2.1), τ2) ∈ coreP1EdgesB)
    (hs2 : Step2PhaseRel 10 τ2 u.2.2 v.2.2 τ3) :
    rkP2 u ≤ rkP2 v ∧ (rkP2 u = rkP2 v → isFourCycleStep u v = true) := by
  have hτ2_bd := mem_coreP1Edges_bounds hm1
  have hm2 := mem_step2PhaseFast10_of_rel hτ2_bd hs2
  have hchk2 := base10_p2_lyapunov_verified
  have h1 : checkP2EdgeProp ((u.1, u.2.1), (v.1, v.2.1), τ2) = true := by
    rcases hm1 with hmA | hmB
    · have hchkA := hchk2.1
      unfold checkP2Chunk at hchkA
      exact List.all_eq_true.mp hchkA _ hmA
    · have hchkB := hchk2.2
      unfold checkP2Chunk at hchkB
      exact List.all_eq_true.mp hchkB _ hmB
  unfold checkP2EdgeProp at h1
  have h2 := List.all_eq_true.mp h1 u.2.2.1 (List.mem_range.mpr hs2.1)
  have h3 := List.all_eq_true.mp h2 u.2.2.2 (List.mem_range.mpr hs2.2.1)
  have h4 := List.all_eq_true.mp h3 (v.2.2, τ3) hm2
  have hu_eta : (u.1, u.2.1, (u.2.2.1, u.2.2.2)) = u := by rcases u with ⟨_, _, ⟨_, _⟩⟩; rfl
  have hv_eta : (v.1, v.2.1, v.2.2) = v := by rcases v with ⟨_, _, _⟩; rfl
  simp only [hu_eta, hv_eta, Bool.and_eq_true, Nat.ble_eq] at h4
  refine ⟨h4.1, fun heq => ?_⟩
  have hb_eq : Nat.beq (rkP2 u) (rkP2 v) = true := Nat.beq_eq.mpr heq
  have hm_cyc := h4.2
  rw [hb_eq] at hm_cyc
  simpa using hm_cyc

/-- **Theorem 2 Part 2 (`base10_alt01_sft_four_cycle`, `m1-report.md` §2) — 100% UNCONDITIONAL**:
Across ALL `10^6` 3-column digit-pair tuples in Base 10, EVERY closed walk `γ` of period `r ≥ 1` in
`P2Edge 10` is locked to a cyclic shift `j ↦ base10SFTCycleAt (idx + j)` of the unique directed
4-cycle `((9,8),(3,2),(0,0)) → ((9,8),(3,3),(5,6)) → ((9,8),(4,4),(8,9)) → ((9,8),(7,6),(7,7))`,
and consequently **`4 ∣ r`**! -/
theorem base10_alt01_sft_four_cycle {r : ℕ} {γ : ℕ → P2Vert}
    (hw : IsClosedP2Walk 10 r γ) :
    4 ∣ r ∧ ∃ idx < 4, ∀ j, γ j = base10SFTCycleAt (idx + j) := by
  rcases hw with ⟨hr, hper, hstep⟩
  have hper_mod : ∀ k, γ (k % r) = γ k := by
    intro k
    have hdiv := (Nat.div_add_mod k r).symm
    conv_rhs => rw [hdiv]
    generalize k / r = q
    induction q with
    | zero => simp
    | succ q ih =>
      have hadd : r * (q + 1) + k % r = (r * q + k % r) + r := by ring
      rw [hadd, hper, ih]
  have hper_mod1 : ∀ j, γ (j % r + 1) = γ (j + 1) := by
    intro j
    have hj1 : j + 1 = r * (j / r) + (j % r + 1) := by
      have := Nat.div_add_mod j r; omega
    rw [hj1]
    generalize j / r = q
    induction q with
    | zero => simp
    | succ q ih =>
      have hadd : r * (q + 1) + (j % r + 1) = (r * q + (j % r + 1)) + r := by ring
      rw [hadd, hper, ih]
  choose τ2_fin hτ2_fin using hstep
  let τ2_base : ℕ → Tau2Phase := fun j => τ2_fin (j % r)
  have hτ2_spec : ∀ j, P1Edge 10 ((γ j).1, (γ j).2.1) ((γ (j + 1)).1, (γ (j + 1)).2.1) (τ2_base j) ∧
      ∃ τ3, Step2PhaseRel 10 (τ2_base j) (γ j).2.2 (γ (j + 1)).2.2 τ3 := by
    intro j
    have hcs := hτ2_fin (j % r)
    change P1Edge 10 ((γ (j % r)).1, (γ (j % r)).2.1)
        ((γ (j % r + 1)).1, (γ (j % r + 1)).2.1) (τ2_base j) ∧
      ∃ τ3, Step2PhaseRel 10 (τ2_base j) (γ (j % r)).2.2 (γ (j % r + 1)).2.2 τ3 at hcs
    rwa [hper_mod j, hper_mod1 j] at hcs
  choose τ1_fin hτ1_fin using fun j => (hτ2_spec j).1
  let τ1_base : ℕ → Tau2Phase := fun j => τ1_fin (j % r)
  have hτ1_spec : ∀ j, P0Edge 10 (γ j).1 (γ (j + 1)).1 (τ1_base j) ∧
      Step2PhaseRel 10 (τ1_base j) (γ j).2.1 (γ (j + 1)).2.1 (τ2_base j) := by
    intro j
    have hτ2_mod : τ2_base (j % r) = τ2_base j := by
      dsimp only [τ2_base]; rw [Nat.mod_mod]
    have hcs := hτ1_fin (j % r)
    change P0Edge 10 (γ (j % r)).1 (γ (j % r + 1)).1 (τ1_base j) ∧
      Step2PhaseRel 10 (τ1_base j) (γ (j % r)).2.1 (γ (j % r + 1)).2.1 (τ2_base (j % r)) at hcs
    rwa [hper_mod j, hper_mod1 j, hτ2_mod] at hcs
  have hrk0_eq := closed_walk_rank_const rkP0 hr (fun j => congrArg Prod.fst (hper j))
    (fun j => (p0_lyapunov_step (hτ1_spec j).1).1)
  have hmem0 : ∀ j, ((γ j).1, (γ (j + 1)).1, τ1_base j) ∈ coreP0Edges :=
    fun j => (p0_lyapunov_step (hτ1_spec j).1).2 (hrk0_eq j)
  let γ1 : ℕ → P1Vert := fun j => ((γ j).1, (γ j).2.1)
  have hrk1_eq := closed_walk_rank_const rkP1 hr
    (fun j => by dsimp only [γ1]; rw [hper j])
    (fun j => (p1_lyapunov_step (u1 := γ1 j) (v1 := γ1 (j + 1)) (hmem0 j) (hτ1_spec j).2).1)
  have hmem1 : ∀ j,
      (((γ j).1, (γ j).2.1), ((γ (j + 1)).1, (γ (j + 1)).2.1), τ2_base j) ∈ coreP1EdgesA ∨
      (((γ j).1, (γ j).2.1), ((γ (j + 1)).1, (γ (j + 1)).2.1), τ2_base j) ∈ coreP1EdgesB :=
    fun j => (p1_lyapunov_step (u1 := γ1 j) (v1 := γ1 (j + 1)) (hmem0 j) (hτ1_spec j).2).2 (hrk1_eq j)
  have hp2_step : ∀ j, rkP2 (γ j) ≤ rkP2 (γ (j + 1)) ∧
      (rkP2 (γ j) = rkP2 (γ (j + 1)) → isFourCycleStep (γ j) (γ (j + 1)) = true) := by
    intro j
    rcases (hτ2_spec j).2 with ⟨τ3, hs2⟩
    exact p2_lyapunov_step (hmem1 j) hs2
  have hrk2_eq := closed_walk_rank_const rkP2 hr hper (fun j => (hp2_step j).1)
  have hcyc_j : ∀ j,
      (γ j = base10SFTCycle0 ∧ γ (j + 1) = base10SFTCycle1) ∨
      (γ j = base10SFTCycle1 ∧ γ (j + 1) = base10SFTCycle2) ∨
      (γ j = base10SFTCycle2 ∧ γ (j + 1) = base10SFTCycle3) ∨
      (γ j = base10SFTCycle3 ∧ γ (j + 1) = base10SFTCycle0) := by
    intro j
    have hs := (hp2_step j).2 (hrk2_eq j)
    unfold isFourCycleStep at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true, eqP2Vert_iff] at hs
    rcases hs with ((h0 | h1) | h2) | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))
  have hstep_idx : ∀ j k, γ j = base10SFTCycleAt k → γ (j + 1) = base10SFTCycleAt (k + 1) := by
    intro j k hu
    rcases hcyc_j j with ⟨h0, hv⟩ | ⟨h1, hv⟩ | ⟨h2, hv⟩ | ⟨h3, hv⟩
    · rw [hu] at h0
      have hk : k % 4 = 0 := by
        have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases hm : k % 4 <;> simp [base10SFTCycleAt, hm, base10SFTCycle0,
          base10SFTCycle1, base10SFTCycle2, base10SFTCycle3] at h0
        rfl
      have hk1 : (k + 1) % 4 = 1 := by omega
      simp [hv, base10SFTCycleAt, hk1]
    · rw [hu] at h1
      have hk : k % 4 = 1 := by
        have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases hm : k % 4 <;> simp [base10SFTCycleAt, hm, base10SFTCycle0,
          base10SFTCycle1, base10SFTCycle2, base10SFTCycle3] at h1
        rfl
      have hk1 : (k + 1) % 4 = 2 := by omega
      simp [hv, base10SFTCycleAt, hk1]
    · rw [hu] at h2
      have hk : k % 4 = 2 := by
        have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases hm : k % 4 <;> simp [base10SFTCycleAt, hm, base10SFTCycle0,
          base10SFTCycle1, base10SFTCycle2, base10SFTCycle3] at h2
        rfl
      have hk1 : (k + 1) % 4 = 3 := by omega
      simp [hv, base10SFTCycleAt, hk1]
    · rw [hu] at h3
      have hk : k % 4 = 3 := by
        have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
        interval_cases hm : k % 4 <;> simp [base10SFTCycleAt, hm, base10SFTCycle0,
          base10SFTCycle1, base10SFTCycle2, base10SFTCycle3] at h3
        rfl
      have hk1 : (k + 1) % 4 = 0 := by omega
      simp [hv, base10SFTCycleAt, hk1]
  have h0_init : ∃ idx < 4, γ 0 = base10SFTCycleAt idx := by
    rcases hcyc_j 0 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
  rcases h0_init with ⟨idx, hidx_lt, hγ0⟩
  have hγ_all : ∀ j, γ j = base10SFTCycleAt (idx + j) := by
    intro j
    induction j with
    | zero => simpa using hγ0
    | succ j ih =>
      have hn := hstep_idx j (idx + j) ih
      simpa [Nat.add_assoc] using hn
  have hclose_idx : base10SFTCycleAt (idx + r) = base10SFTCycleAt idx := by
    have h0_per : γ r = γ 0 := by simpa using hper 0
    rw [← hγ_all r, ← hγ0, h0_per]
  have hdvd : 4 ∣ r := by
    have hlt1 : (idx + r) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hmod_eq : (idx + r) % 4 = idx := by
      unfold base10SFTCycleAt at hclose_idx
      generalize hm : (idx + r) % 4 = m at hlt1 hclose_idx
      have hidx_mod : idx % 4 = idx := Nat.mod_eq_of_lt hidx_lt
      rw [hidx_mod] at hclose_idx
      interval_cases idx <;> interval_cases m <;>
        simp [base10SFTCycle0, base10SFTCycle1, base10SFTCycle2, base10SFTCycle3] at hclose_idx
      all_goals rfl
    omega
  exact ⟨hdvd, idx, hidx_lt, hγ_all⟩

/-- **Theorem 2 Part 1 (`base10_alt01_eight_dvd_period`, `m1-report.md` §2) — 100% UNCONDITIONAL**:
For **EVERY** valid closed Base-10 `k`-run (`k ≥ 1`) periodic template `T` of period `p = 2 * r`
(`r ≥ 1`, arbitrary positive slopes, arbitrary finite blocks `A_0, ..., A_k` of unbounded widths)
realizing alternating overflow `(1, 0)^r` OR `(0, 1)^r`, **`4 ∣ r` and `8 ∣ p`**!
Consequently, `(01)^r` and `(10)^r` are **unconditionally impossible** across ALL widths in Base 10
at `p = 2, 4, 6, 10, 12, 14, 18, 20, 22, 26, 28, 30, ...`! -/
theorem base10_alt01_eight_dvd_period {T : KRunTemplate} {r Δ : ℕ}
    (hV : T.Valid) (hb10 : T.b = 10) (hr : 1 ≤ r) (hCl : T.Closes (2 * r) Δ)
    (hov : (∀ j < r, T.overflowBit (2 * j) = 1 ∧ T.overflowBit (2 * j + 1) = 0) ∨
           (∀ j < r, T.overflowBit (2 * j) = 0 ∧ T.overflowBit (2 * j + 1) = 1)) :
    4 ∣ r ∧ 8 ∣ 2 * r := by
  have hw : ∃ γ, IsClosedP2Walk 10 r γ := by
    rcases hov with h10 | h01
    · rcases krun_alt10_induces_closed_p2_walk hV hr hCl h10 with ⟨γ, hγ⟩
      rw [hb10] at hγ
      exact ⟨γ, hγ⟩
    · rcases krun_alt01_induces_closed_p2_walk hV hr hCl h01 with ⟨γ, hγ⟩
      rw [hb10] at hγ
      exact ⟨γ, hγ⟩
  rcases hw with ⟨γ, hγ⟩
  have h4 : 4 ∣ r := (base10_alt01_sft_four_cycle hγ).1
  rcases h4 with ⟨q, rfl⟩
  exact ⟨⟨q, rfl⟩, ⟨q, by omega⟩⟩

/-! ## 4. Theorem 2 Part 3: Base-6 Period-1 Fixed-Point Survival at All `r ≥ 1` -/

/-- **Theorem 2 Part 3a (`base6_alt01_fixed_point_exists`, `m1-report.md` §2)**:
In Base 6, BOTH `((5, 4), (2, 1), (2, 2))` and `((5, 4), (2, 1), (2, 3))` are genuine period-1
self-loops in `P2Edge 6`! -/
theorem base6_alt01_fixed_point_exists :
    P2Edge 6 base6SelfLoopA base6SelfLoopA ∧
    P2Edge 6 base6SelfLoopB base6SelfLoopB :=
  ⟨p2Edge_of_hasP2EdgeBool (by decide),
   p2Edge_of_hasP2EdgeBool (by decide)⟩

/-- **Theorem 2 Part 3b (`base6_alt01_closed_walk_every_r`)**:
In Base 6, a valid `r`-periodic closed walk in `P2Edge 6` exists for **every** `r ≥ 1`
(including the 3-column SFT graph at `p = 12, r = 6` where `4 ∤ 6`; this establishes
graph-level survival in `P2Edge 6` alone, not numerical Lychrel template existence). -/
theorem base6_alt01_closed_walk_every_r {r : ℕ} (hr : 1 ≤ r) :
    ∃ γ : ℕ → P2Vert, IsClosedP2Walk 6 r γ :=
  ⟨fun _ => base6SelfLoopA, hr, fun _ => rfl, fun _ => base6_alt01_fixed_point_exists.1⟩

end LychrelBase10NoGo
