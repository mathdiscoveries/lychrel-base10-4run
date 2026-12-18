/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo

/-!
# Sanity Tests & Kernel-Bound Hypothesis-Satisfiability Witnesses (`LychrelBase10NoGo.Sanity`)

Provides:
1. Affirmative and negative definition tests covering 100% of the non-Sort Trusted
   Definition Surface of `Challenge.lean` (all 81 `def` and parameterized `inductive`
   symbols);
2. Exact kernel-bound hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing
   compared theorem in `Challenge.lean` (including the cited-hypothesis form for
   `base10_no_krun_template_le_15_nogo`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace LychrelBase10NoGo.Sanity

/-! ## 1. Concrete Sample Templates & Symbolic-Step Helpers -/

/-- Simple valid Base-10 1-run template `9 0^m 1` (`stepOverflow 10 = [1, 0]`). -/
def sampleBase10Alt10 (m0 : ℕ) : KRunTemplate where
  b := 10
  k := 1
  m0 := m0
  blocks := fun i => match i.1 with
    | 0 => [9]
    | _ => [1]
  runDigit := fun _ => 0
  slope := fun _ => 1
  offset := fun _ => 0

/-- Valid Base-10 2-run template `2 1^m 2 8^m 2` with non-extremal `PROP` outer digits `(1, 8)`. -/
def sampleBase10NonExtremal (m0 : ℕ) : KRunTemplate where
  b := 10
  k := 2
  m0 := m0
  blocks := fun _ => [2]
  runDigit := fun j => match j.1 with
    | 0 => 1
    | _ => 8
  slope := fun _ => 1
  offset := fun _ => 0

/-- Valid Base-10 3-run `OUTER_PROP` template `2 9^m 2 3^m 2 0^m 2` with central digit `3`
and inner slope `μ = 3 mod 9`. -/
def sampleBase10OuterProp3Run (m0 : ℕ) : KRunTemplate where
  b := 10
  k := 3
  m0 := m0
  blocks := fun _ => [2]
  runDigit := fun j => match j.1 with
    | 0 => 9
    | 1 => 3
    | _ => 0
  slope := fun _ => 1
  offset := fun _ => 0

/-- Invalid template with base `b = 1` for negative `KRunTemplate.Valid` testing. -/
def invalidBase1Template : KRunTemplate where
  b := 1
  k := 1
  m0 := 0
  blocks := fun _ => []
  runDigit := fun _ => 0
  slope := fun _ => 1
  offset := fun _ => 0

/-- Concrete Base-2 2-run template `(11 0^m 1000 1^m 01)_2`: phase-1 shift of Duncan's family,
closing in `p = 4` steps with `Δ = 1` and stabilized alternating overflow `(1, 0, 1, 0)`. -/
def duncanStep1Template (m0 : ℕ) : KRunTemplate where
  b := 2
  k := 2
  m0 := m0
  blocks := fun i => match i.1 with
    | 0 => [1, 1]
    | 1 => [1, 0, 0, 0]
    | _ => [0, 1]
  runDigit := fun j => match j.1 with
    | 0 => 0
    | _ => 1
  slope := fun _ => 1
  offset := fun _ => 0

private def duncanStep1Segs : List Seg :=
  [⟨1, 0, 2⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩, ⟨0, 0, 3⟩, ⟨1, 1, 0⟩, ⟨0, 0, 1⟩, ⟨1, 0, 1⟩]

private def sampleBase10Alt10Segs : List Seg :=
  [⟨9, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩]

private theorem evalSegs_digits_lt {b : ℕ} :
    ∀ {L : List Seg} {m : ℕ}, (∀ s ∈ L, s.digit < b) →
      ∀ d ∈ evalSegs L m, d < b
  | [], _, _, _, hd => by simp [evalSegs] at hd
  | s :: ss, m, hall, d, hd => by
    simp only [evalSegs, List.mem_append, Seg.eval, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | hd'
    · exact hall s (List.mem_cons_self ..)
    · exact evalSegs_digits_lt (fun x hx => hall x (List.mem_cons_of_mem s hx)) d hd'

private theorem symOverflowAt_eq_fast (b t : ℕ) (W : List Seg) :
    symOverflowAt b t W =
      let W' := symWordIterFast b t W
      (symAddPairedB b (coRefineFuel (2 * W'.length) W'.reverse W') 0).2 := by
  dsimp only
  unfold symOverflowAt symRevAddStep symRevAddRaw
  rw [symWordIterFast_eq, symAddPairedB_eq,
    coRefineFuel_eq (2 * (symWordIter b t W).length) (symWordIter b t W).reverse
      (symWordIter b t W) (by simp; omega)]

private theorem sampleBase10Alt10_valid (m0 : ℕ) : KRunTemplate.Valid (sampleBase10Alt10 m0) := by
  have hblk : ∀ i : Fin 2, ∀ d ∈ (sampleBase10Alt10 m0).blocks i, d < 10 := by
    intro i; fin_cases i <;> dsimp [sampleBase10Alt10] <;> decide
  have hrd : ∀ j : Fin 1, (sampleBase10Alt10 m0).runDigit j < 10 := by
    intro j; fin_cases j; dsimp [sampleBase10Alt10]; decide
  have hsl : ∀ j : Fin 1, 1 ≤ (sampleBase10Alt10 m0).slope j := by
    intro j; fin_cases j; dsimp [sampleBase10Alt10]; decide
  refine ⟨by dsimp [sampleBase10Alt10]; decide, by dsimp [sampleBase10Alt10]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [sampleBase10Alt10]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 10) 1 (sampleBase10Alt10 m0).blocks
      (sampleBase10Alt10 m0).runDigit (sampleBase10Alt10 m0).slope
      (sampleBase10Alt10 m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (sampleBase10Alt10 m0).evalWord m, d < 10 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((sampleBase10Alt10 m0).evalWord m).head? = some 9 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, sampleBase10Alt10,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j; dsimp [sampleBase10Alt10]; decide
  · intro j; fin_cases j; dsimp [sampleBase10Alt10]; decide
  · intro i hi _; dsimp [sampleBase10Alt10] at hi; omega

private theorem sampleBase10NonExtremal_valid (m0 : ℕ) : KRunTemplate.Valid (sampleBase10NonExtremal m0) := by
  have hblk : ∀ i : Fin 3, ∀ d ∈ (sampleBase10NonExtremal m0).blocks i, d < 10 := by
    intro i; fin_cases i <;> dsimp [sampleBase10NonExtremal] <;> decide
  have hrd : ∀ j : Fin 2, (sampleBase10NonExtremal m0).runDigit j < 10 := by
    intro j; fin_cases j <;> dsimp [sampleBase10NonExtremal] <;> decide
  have hsl : ∀ j : Fin 2, 1 ≤ (sampleBase10NonExtremal m0).slope j := by
    intro j; fin_cases j <;> dsimp [sampleBase10NonExtremal] <;> decide
  refine ⟨by dsimp [sampleBase10NonExtremal]; decide, by dsimp [sampleBase10NonExtremal]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [sampleBase10NonExtremal]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 10) 2 (sampleBase10NonExtremal m0).blocks
      (sampleBase10NonExtremal m0).runDigit (sampleBase10NonExtremal m0).slope
      (sampleBase10NonExtremal m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (sampleBase10NonExtremal m0).evalWord m, d < 10 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((sampleBase10NonExtremal m0).evalWord m).head? = some 2 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, sampleBase10NonExtremal,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j <;> dsimp [sampleBase10NonExtremal] <;> decide
  · intro j; fin_cases j <;> dsimp [sampleBase10NonExtremal] <;> decide
  · intro i hi hzero
    have hi0 : i = 0 := by dsimp [sampleBase10NonExtremal] at hi; omega
    subst hi0
    simp [sampleBase10NonExtremal] at hzero

private theorem sampleBase10OuterProp3Run_valid (m0 : ℕ) : KRunTemplate.Valid (sampleBase10OuterProp3Run m0) := by
  have hblk : ∀ i : Fin 4, ∀ d ∈ (sampleBase10OuterProp3Run m0).blocks i, d < 10 := by
    intro i; fin_cases i <;> dsimp [sampleBase10OuterProp3Run] <;> decide
  have hrd : ∀ j : Fin 3, (sampleBase10OuterProp3Run m0).runDigit j < 10 := by
    intro j; fin_cases j <;> dsimp [sampleBase10OuterProp3Run] <;> decide
  have hsl : ∀ j : Fin 3, 1 ≤ (sampleBase10OuterProp3Run m0).slope j := by
    intro j; fin_cases j <;> dsimp [sampleBase10OuterProp3Run] <;> decide
  refine ⟨by dsimp [sampleBase10OuterProp3Run]; decide, by dsimp [sampleBase10OuterProp3Run]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [sampleBase10OuterProp3Run]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 10) 3 (sampleBase10OuterProp3Run m0).blocks
      (sampleBase10OuterProp3Run m0).runDigit (sampleBase10OuterProp3Run m0).slope
      (sampleBase10OuterProp3Run m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (sampleBase10OuterProp3Run m0).evalWord m, d < 10 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((sampleBase10OuterProp3Run m0).evalWord m).head? = some 2 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, sampleBase10OuterProp3Run,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j <;> dsimp [sampleBase10OuterProp3Run] <;> decide
  · intro j; fin_cases j <;> dsimp [sampleBase10OuterProp3Run] <;> decide
  · intro i hi hzero
    have hi_lt : i < 2 := by dsimp [sampleBase10OuterProp3Run] at hi; omega
    interval_cases i <;> simp [sampleBase10OuterProp3Run] at hzero

private theorem duncanStep1Template_valid (m0 : ℕ) : KRunTemplate.Valid (duncanStep1Template m0) := by
  have hblk : ∀ i : Fin 3, ∀ d ∈ (duncanStep1Template m0).blocks i, d < 2 := by
    intro i; fin_cases i <;> dsimp [duncanStep1Template] <;> decide
  have hrd : ∀ j : Fin 2, (duncanStep1Template m0).runDigit j < 2 := by
    intro j; fin_cases j <;> dsimp [duncanStep1Template] <;> decide
  have hsl : ∀ j : Fin 2, 1 ≤ (duncanStep1Template m0).slope j := by
    intro j; fin_cases j <;> dsimp [duncanStep1Template] <;> decide
  refine ⟨by dsimp [duncanStep1Template]; decide, by dsimp [duncanStep1Template]; decide,
    hblk, hrd, hsl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _ j; dsimp [duncanStep1Template]; omega
  · intro m _
    have hsemi := buildTemplateSegs_semiWF (b := 2) 2 (duncanStep1Template m0).blocks
      (duncanStep1Template m0).runDigit (duncanStep1Template m0).slope
      (duncanStep1Template m0).offset hblk hrd hsl
    have hlt : ∀ d ∈ (duncanStep1Template m0).evalWord m, d < 2 :=
      evalSegs_digits_lt (fun s hs => (hsemi s hs).1)
    have hhead : ((duncanStep1Template m0).evalWord m).head? = some 1 := by
      simp [KRunTemplate.evalWord, KRunTemplate.toRawSegs, duncanStep1Template,
        buildTemplateSegs, blockToSegs, evalSegs, Seg.eval, Seg.lenInt]
    exact ⟨fun h => by rw [h] at hhead; simp at hhead, hlt, by rw [hhead]; decide⟩
  · intro j; fin_cases j <;> dsimp [duncanStep1Template] <;> decide
  · intro j; fin_cases j <;> dsimp [duncanStep1Template] <;> decide
  · intro i hi hzero
    have hi0 : i = 0 := by dsimp [duncanStep1Template] at hi; omega
    subst hi0
    simp [duncanStep1Template] at hzero

private theorem duncanBase2_canon_segs (m0 : ℕ) :
    (duncanBase2Template m0).canonSegs = duncanBase2Segs := by
  unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs duncanBase2Segs duncanBase2Template
  dsimp only
  rw [← coalesceSegsB_eq, ← coalesceSegsB_eq]
  decide

private theorem duncanBase2_alt01_stab (m0 : ℕ) (hV : KRunTemplate.Valid (duncanBase2Template m0)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ j < 2,
      stepOverflow 2 ((revAddWord 2)^[2 * j] ((duncanBase2Template m0).evalWord m)) = 0 ∧
      stepOverflow 2 ((revAddWord 2)^[2 * j + 1] ((duncanBase2Template m0).evalWord m)) = 1 := by
  have hcan : IsCanonicalWord 2 duncanBase2Segs := by
    rw [← duncanBase2_canon_segs m0]
    exact hV.canonSegs_canonical
  rcases (symWordIter_spec (b := 2) (by decide) 4 hcan).2.2.2.2 with ⟨M4, hM4⟩
  have hov0 : symOverflowAt 2 0 duncanBase2Segs = 0 := by
    rw [symOverflowAt_eq_fast]
    have hinit : duncanBase2Segs =
        coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
      (coalesceSegsB_eq _).symm
    rw [hinit]; decide
  have hov1 : symOverflowAt 2 1 duncanBase2Segs = 1 := by
    rw [symOverflowAt_eq_fast]
    have hinit : duncanBase2Segs =
        coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
      (coalesceSegsB_eq _).symm
    rw [hinit]; decide
  have hov2 : symOverflowAt 2 2 duncanBase2Segs = 0 := by
    rw [symOverflowAt_eq_fast]
    have hinit : duncanBase2Segs =
        coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
      (coalesceSegsB_eq _).symm
    rw [hinit]; decide
  have hov3 : symOverflowAt 2 3 duncanBase2Segs = 1 := by
    rw [symOverflowAt_eq_fast]
    have hinit : duncanBase2Segs =
        coalesceSegsB (blockToSegs [1, 0] ++ [⟨1, 1, 0⟩] ++ blockToSegs [0, 1] ++ [⟨0, 1, 0⟩]) :=
      (coalesceSegsB_eq _).symm
    rw [hinit]; decide
  refine ⟨max M4 (wordThresh (duncanBase2Template m0).toRawSegs), fun m hm j hj => ?_⟩
  have hcoal : evalSegs duncanBase2Segs m = (duncanBase2Template m0).evalWord m := by
    rw [← duncanBase2_canon_segs m0]
    exact (evalSegs_coalesceSegs hV.rawSegs_semiWF (le_trans (le_max_right _ _) hm)).2
  have hst := (hM4 m (le_trans (le_max_left _ _) hm)).2
  rw [hcoal] at hst
  interval_cases j
  · exact ⟨(hst 0 (by decide)).symm.trans hov0, (hst 1 (by decide)).symm.trans hov1⟩
  · exact ⟨(hst 2 (by decide)).symm.trans hov2, (hst 3 (by decide)).symm.trans hov3⟩

private theorem closes_of_symWordIter_shift_sanity
    {T : KRunTemplate} {p Δ : ℕ}
    (hV : KRunTemplate.Valid T) (hp : 1 ≤ p) (hΔ : 1 ≤ Δ)
    (hsym : symWordIter T.b p T.canonSegs = shiftSegs T.canonSegs Δ)
    (hM : ∀ m ≥ T.m0,
      evalSegs (symWordIter T.b p T.canonSegs) m = (revAddWord T.b)^[p] (evalSegs T.canonSegs m))
    (hW : wordThresh T.toRawSegs ≤ T.m0) :
    KRunTemplate.Closes T p Δ := by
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

private theorem duncanStep1_closes_and_alt10 :
    ∃ (m0 M : ℕ),
      KRunTemplate.Valid (duncanStep1Template m0) ∧
      KRunTemplate.Closes (duncanStep1Template m0) 4 1 ∧
      ∀ m ≥ M, ∀ j < 2,
        stepOverflow 2 ((revAddWord 2)^[2 * j] ((duncanStep1Template m0).evalWord m)) = 1 ∧
        stepOverflow 2 ((revAddWord 2)^[2 * j + 1] ((duncanStep1Template m0).evalWord m)) = 0 := by
  have hcanon : ∀ n : ℕ, (duncanStep1Template n).canonSegs = duncanStep1Segs := fun n => by
    unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs duncanStep1Segs duncanStep1Template
    dsimp only
    rw [← coalesceSegsB_eq]
    decide
  have h4step : symWordIter 2 4 duncanStep1Segs = shiftSegs duncanStep1Segs 1 := by
    rw [← symWordIterFast_eq, ← eqSegList_iff]
    decide
  have hV0 := duncanStep1Template_valid 0
  have hcan0 : IsCanonicalWord 2 duncanStep1Segs := by
    rw [← hcanon 0]
    exact hV0.canonSegs_canonical
  rcases (symWordIter_spec (b := 2) (by decide) 4 hcan0).2.2.2.2 with ⟨M4, hM4⟩
  obtain ⟨m0, hM4le, hWle⟩ :
      ∃ m0 : ℕ, M4 ≤ m0 ∧ wordThresh (duncanStep1Template 0).toRawSegs ≤ m0 :=
    ⟨max M4 (wordThresh (duncanStep1Template 0).toRawSegs), le_max_left _ _, le_max_right _ _⟩
  have hVm := duncanStep1Template_valid m0
  have hb : (duncanStep1Template m0).b = 2 := rfl
  have hm0 : (duncanStep1Template m0).m0 = m0 := rfl
  have hraw : (duncanStep1Template m0).toRawSegs = (duncanStep1Template 0).toRawSegs := rfl
  have hcanm : (duncanStep1Template m0).canonSegs = duncanStep1Segs := hcanon m0
  have hW : wordThresh (duncanStep1Template m0).toRawSegs ≤ (duncanStep1Template m0).m0 := by
    rw [hraw, hm0]; exact hWle
  have hsym : symWordIter (duncanStep1Template m0).b 4 (duncanStep1Template m0).canonSegs =
      shiftSegs (duncanStep1Template m0).canonSegs 1 := by
    rw [hb, hcanm]; exact h4step
  have hM : ∀ m ≥ (duncanStep1Template m0).m0,
      evalSegs (symWordIter (duncanStep1Template m0).b 4 (duncanStep1Template m0).canonSegs) m =
        (revAddWord (duncanStep1Template m0).b)^[4] (evalSegs (duncanStep1Template m0).canonSegs m) := by
    intro m hm
    rw [hb, hcanm]
    exact (hM4 m (le_trans hM4le (hm0 ▸ hm))).1
  have hov0 : symOverflowAt 2 0 duncanStep1Segs = 1 := by rw [symOverflowAt_eq_fast]; decide
  have hov1 : symOverflowAt 2 1 duncanStep1Segs = 0 := by rw [symOverflowAt_eq_fast]; decide
  have hov2 : symOverflowAt 2 2 duncanStep1Segs = 1 := by rw [symOverflowAt_eq_fast]; decide
  have hov3 : symOverflowAt 2 3 duncanStep1Segs = 0 := by rw [symOverflowAt_eq_fast]; decide
  refine ⟨m0, m0, hVm, closes_of_symWordIter_shift_sanity hVm (by decide) (by decide) hsym hM hW, ?_⟩
  intro m hm j hj
  have hcoal : evalSegs duncanStep1Segs m = (duncanStep1Template m0).evalWord m := by
    rw [← hcanm]
    exact (evalSegs_coalesceSegs hVm.rawSegs_semiWF (le_trans hW (hm0.symm ▸ hm))).2
  have hst := (hM4 m (le_trans hM4le hm)).2
  rw [hcoal] at hst
  interval_cases j
  · exact ⟨(hst 0 (by decide)).symm.trans hov0, (hst 1 (by decide)).symm.trans hov1⟩
  · exact ⟨(hst 2 (by decide)).symm.trans hov2, (hst 3 (by decide)).symm.trans hov3⟩

private theorem sampleBase10Alt10_ov_stab :
    ∃ M : ℕ, ∀ m ≥ M,
      stepOverflow 10 ((revAddWord 10)^[0] ((sampleBase10Alt10 0).evalWord m)) = 1 ∧
      stepOverflow 10 ((revAddWord 10)^[1] ((sampleBase10Alt10 0).evalWord m)) = 0 := by
  have hcanon : (sampleBase10Alt10 0).canonSegs = sampleBase10Alt10Segs := by
    unfold KRunTemplate.canonSegs KRunTemplate.toRawSegs sampleBase10Alt10Segs sampleBase10Alt10
    dsimp only
    rw [← coalesceSegsB_eq]
    decide
  have hV := sampleBase10Alt10_valid 0
  have hcan : IsCanonicalWord 10 sampleBase10Alt10Segs := by
    rw [← hcanon]
    exact hV.canonSegs_canonical
  rcases (symWordIter_spec (b := 10) (by decide) 2 hcan).2.2.2.2 with ⟨M2, hM2⟩
  have hov0 : symOverflowAt 10 0 sampleBase10Alt10Segs = 1 := by rw [symOverflowAt_eq_fast]; decide
  have hov1 : symOverflowAt 10 1 sampleBase10Alt10Segs = 0 := by rw [symOverflowAt_eq_fast]; decide
  refine ⟨max M2 (wordThresh (sampleBase10Alt10 0).toRawSegs), fun m hm => ?_⟩
  have hcoal : evalSegs sampleBase10Alt10Segs m = (sampleBase10Alt10 0).evalWord m := by
    rw [← hcanon]
    exact (evalSegs_coalesceSegs hV.rawSegs_semiWF (le_trans (le_max_right _ _) hm)).2
  have hst := (hM2 m (le_trans (le_max_left _ _) hm)).2
  rw [hcoal] at hst
  exact ⟨(hst 0 (by decide)).symm.trans hov0, (hst 1 (by decide)).symm.trans hov1⟩

/-! ## 2. Affirmative & Negative Definition Tests (100% of Challenge.lean Surface) -/

-- 2.1 Reverse-and-add semantics (11 defs)

theorem revNat_pos : revNat 10 12 = 21 := by
  have h12 : ofDigitsMSB 10 [1, 2] = 12 := by decide
  have hv : ValidMSB 10 [1, 2] := ⟨by decide, by decide, by decide⟩
  rw [← h12, revNat_ofDigitsMSB (by decide) hv]
  decide

theorem revNat_neg : revNat 10 12 ≠ 12 := by
  rw [revNat_pos]; decide

theorem revAddStep_pos : revAddStep 10 12 = 33 := by
  have h12 : ofDigitsMSB 10 [1, 2] = 12 := by decide
  have hv : ValidMSB 10 [1, 2] := ⟨by decide, by decide, by decide⟩
  rw [← h12, ← ofDigitsMSB_revAddWord (by decide) hv]
  decide

theorem revAddStep_neg : revAddStep 10 12 ≠ 24 := by
  rw [revAddStep_pos]; decide

theorem isPalindromeNat_pos : IsPalindromeNat 10 121 := by
  have h121 : ofDigitsMSB 10 [1, 2, 1] = 121 := by decide
  have hv : ValidMSB 10 [1, 2, 1] := ⟨by decide, by decide, by decide⟩
  rw [← h121, isPalindromeNat_ofDigitsMSB (by decide) hv]
  rfl

theorem isPalindromeNat_neg : ¬ IsPalindromeNat 10 12 := by
  have h12 : ofDigitsMSB 10 [1, 2] = 12 := by decide
  have hv : ValidMSB 10 [1, 2] := ⟨by decide, by decide, by decide⟩
  rw [← h12, isPalindromeNat_ofDigitsMSB (by decide) hv]
  decide

theorem isLychrelNat_pos : ∃ m0 : ℕ, IsLychrelNat 2 ((duncanBase2Template m0).evalNat m0) := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨m0, krun_template_all_lychrel hL m0 (le_refl m0)⟩

theorem isLychrelNat_neg : ¬ IsLychrelNat 10 121 := by
  intro h
  exact h 0 isPalindromeNat_pos

theorem ofDigitsMSB_pos : ofDigitsMSB 10 [1, 2, 3] = 123 := by decide

theorem ofDigitsMSB_neg : ofDigitsMSB 10 [1, 2, 3] ≠ 321 := by decide

theorem validMSB_pos : ValidMSB 10 [1, 2] :=
  ⟨by decide, by decide, by decide⟩

theorem validMSB_neg : ¬ ValidMSB 10 [0, 1] := by
  intro h
  exact h.2.2 rfl

theorem addLSBAux_pos : addLSBAux 10 [9] [2] 0 = ([1], 1) := by decide

theorem addLSBAux_neg : addLSBAux 10 [9] [2] 0 ≠ ([1], 0) := by decide

theorem finishMSB_pos : finishMSB ([1, 2], 1) = [1, 2, 1] := by decide

theorem finishMSB_neg : finishMSB ([1, 2], 1) ≠ [2, 1] := by decide

theorem revAddWord_pos : revAddWord 10 [1, 2] = [3, 3] := by decide

theorem revAddWord_neg : revAddWord 10 [1, 2] ≠ [2, 1] := by decide

theorem stepOverflow_pos : stepOverflow 10 [9, 1] = 1 := by decide

theorem stepOverflow_neg : stepOverflow 10 [1, 2] ≠ 1 := by decide

theorem symDigitMap_pos : symDigitMap 10 3 = 6 := by decide

theorem symDigitMap_neg : symDigitMap 10 3 ≠ 3 := by decide

-- 2.2 Segments & KRunTemplate (13 defs)

theorem seg_lenInt_pos : (⟨1, 2, 3⟩ : Seg).lenInt 4 = 11 := by decide

theorem seg_lenInt_neg : (⟨1, 2, 3⟩ : Seg).lenInt 4 ≠ 10 := by decide

theorem seg_eval_pos : (⟨7, 1, 1⟩ : Seg).eval 2 = [7, 7, 7] := by decide

theorem seg_eval_neg : (⟨7, 1, 1⟩ : Seg).eval 2 ≠ [7, 7] := by decide

theorem evalSegs_pos : evalSegs [⟨1, 0, 1⟩, ⟨0, 1, 0⟩] 2 = [1, 0, 0] := by decide

theorem evalSegs_neg : evalSegs [⟨1, 0, 1⟩, ⟨0, 1, 0⟩] 2 ≠ [1, 0] := by decide

theorem firstGrow_pos : firstGrow [⟨1, 0, 1⟩, ⟨9, 1, 0⟩, ⟨0, 1, 0⟩] = some 9 := by decide

theorem firstGrow_neg : firstGrow [⟨1, 0, 1⟩] ≠ some 1 := by decide

theorem lastGrow_pos : lastGrow [⟨1, 0, 1⟩, ⟨9, 1, 0⟩, ⟨0, 1, 0⟩] = some 0 := by decide

theorem lastGrow_neg : lastGrow [⟨1, 0, 1⟩] ≠ some 1 := by decide

theorem blockToSegs_pos : blockToSegs [1, 2] = [⟨1, 0, 1⟩, ⟨2, 0, 1⟩] := by decide

theorem blockToSegs_neg : blockToSegs [1, 2] ≠ [] := by decide

theorem buildTemplateSegs_pos :
    buildTemplateSegs 1 (fun i => if i.1 = 0 then [9] else [1])
      (fun _ => 0) (fun _ => 1) (fun _ => 0) =
    [⟨9, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩] := by
  decide

theorem buildTemplateSegs_neg :
    buildTemplateSegs 1 (fun i => if i.1 = 0 then [9] else [1])
      (fun _ => 0) (fun _ => 1) (fun _ => 0) ≠ [] := by
  decide

theorem toRawSegs_pos :
    KRunTemplate.toRawSegs (sampleBase10Alt10 0) = [⟨9, 0, 1⟩, ⟨0, 1, 0⟩, ⟨1, 0, 1⟩] := by
  decide

theorem toRawSegs_neg : KRunTemplate.toRawSegs (sampleBase10Alt10 0) ≠ [] := by decide

theorem evalWord_pos : KRunTemplate.evalWord (sampleBase10Alt10 0) 2 = [9, 0, 0, 1] := by decide

theorem evalWord_neg : KRunTemplate.evalWord (sampleBase10Alt10 0) 2 ≠ [9, 1] := by decide

theorem evalNat_pos : KRunTemplate.evalNat (sampleBase10Alt10 0) 2 = 9001 := by
  unfold KRunTemplate.evalNat
  rw [evalWord_pos]
  decide

theorem evalNat_neg : KRunTemplate.evalNat (sampleBase10Alt10 0) 2 ≠ 901 := by
  rw [evalNat_pos]; decide

theorem valid_pos : KRunTemplate.Valid (sampleBase10Alt10 0) := sampleBase10Alt10_valid 0

theorem valid_neg : ¬ KRunTemplate.Valid invalidBase1Template := by
  intro h
  exact absurd h.1 (by decide)

theorem closes_pos : ∃ m0 : ℕ, KRunTemplate.Closes (duncanBase2Template m0) 4 1 := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨m0, hL.2.1⟩

theorem closes_neg : ¬ KRunTemplate.Closes (sampleBase10Alt10 0) 1 1 := by
  intro hCl
  exact base10_no_krun_period_1 (sampleBase10Alt10_valid 0) rfl hCl

theorem isLychrelTemplate_pos : ∃ m0 : ℕ, KRunTemplate.IsLychrelTemplate (duncanBase2Template m0) 4 1 :=
  duncan_base2_tworun_lychrel

theorem isLychrelTemplate_neg : ¬ KRunTemplate.IsLychrelTemplate (sampleBase10Alt10 0) 1 1 := by
  intro hL
  exact closes_neg hL.2.1

-- 2.3 Structural-fuel symbolic step & outer projections (8 defs)

theorem coRefineFuel_pos :
    coRefineFuel 2 [⟨1, 1, 0⟩] [⟨0, 1, 0⟩] = [⟨1, 0, 1, 0⟩] := by
  decide

theorem coRefineFuel_neg :
    coRefineFuel 2 [⟨1, 1, 0⟩] [⟨0, 1, 0⟩] ≠ [] := by
  decide

theorem insertSegB_pos :
    insertSegB ⟨1, 0, 1⟩ [⟨1, 1, 0⟩] = [⟨1, 1, 1⟩] := by
  decide

theorem insertSegB_neg :
    insertSegB ⟨1, 0, 1⟩ [⟨1, 1, 0⟩] ≠ [⟨1, 0, 1⟩, ⟨1, 1, 0⟩] := by
  decide

theorem coalesceSegsB_pos :
    coalesceSegsB [⟨1, 0, 1⟩, ⟨1, 0, 1⟩] = [⟨1, 0, 2⟩] := by
  decide

theorem coalesceSegsB_neg :
    coalesceSegsB [⟨1, 0, 1⟩, ⟨1, 0, 1⟩] ≠ [] := by
  decide

theorem symAddOneB_pos :
    symAddOneB 10 ⟨0, 9, 1, 0⟩ 0 = ([⟨9, 1, 0⟩], 0) := by
  decide

theorem symAddOneB_neg :
    symAddOneB 10 ⟨0, 9, 1, 0⟩ 0 ≠ ([⟨0, 1, 0⟩], 1) := by
  decide

theorem symAddPairedB_pos :
    symAddPairedB 10 [⟨0, 9, 1, 0⟩] 0 = ([⟨9, 1, 0⟩], 0) := by
  decide

theorem symAddPairedB_neg :
    symAddPairedB 10 [⟨0, 9, 1, 0⟩] 0 ≠ ([], 0) := by
  decide

theorem symWordIterFast_pos :
    symWordIterFast 10 0 [⟨9, 0, 1⟩] = [⟨9, 0, 1⟩] := by
  decide

theorem symWordIterFast_neg :
    symWordIterFast 10 0 [⟨9, 0, 1⟩] ≠ [] := by
  decide

theorem outerFirstDigitFast_pos :
    (duncanBase2Template 0).outerFirstDigitFast 0 = 1 := by
  decide

theorem outerFirstDigitFast_neg :
    (duncanBase2Template 0).outerFirstDigitFast 0 ≠ 0 := by
  decide

theorem outerLastDigitFast_pos :
    (duncanBase2Template 0).outerLastDigitFast 0 = 0 := by
  decide

theorem outerLastDigitFast_neg :
    (duncanBase2Template 0).outerLastDigitFast 0 ≠ 1 := by
  decide

-- 2.4 Space-Time SFT definitions (13 defs)

theorem tau0Init_pos : tau0Init = ⟨0, 1, 1, 0, 0⟩ := rfl

theorem tau0Init_neg : tau0Init ≠ ⟨0, 0, 0, 0, 0⟩ := by decide

theorem step2PhaseRel_pos : ∃ τ1, Step2PhaseRel 6 tau0Init (5, 4) (5, 4) τ1 := by
  rcases base6_alt01_fixed_point_exists.1 with ⟨_, ⟨τ1, h0, _⟩, _⟩
  exact ⟨τ1, h0.2.2⟩

theorem step2PhaseRel_neg : ¬ Step2PhaseRel 10 tau0Init (10, 0) (0, 0) tau0Init := by
  intro h
  exact absurd h.1 (by decide)

theorem p0Edge_pos : ∃ τ1, P0Edge 6 (5, 4) (5, 4) τ1 := by
  rcases base6_alt01_fixed_point_exists.1 with ⟨_, ⟨τ1, h0, _⟩, _⟩
  exact ⟨τ1, h0⟩

theorem p0Edge_neg : ¬ P0Edge 10 (0, 0) (0, 0) tau0Init := by
  intro h
  exact absurd h.1 (by decide)

theorem p1Edge_pos : ∃ τ2, P1Edge 6 ((5, 4), (2, 1)) ((5, 4), (2, 1)) τ2 := by
  rcases base6_alt01_fixed_point_exists.1 with ⟨τ2, h1, _⟩
  exact ⟨τ2, h1⟩

theorem p1Edge_neg : ¬ P1Edge 10 ((0, 0), (0, 0)) ((0, 0), (0, 0)) tau0Init := by
  rintro ⟨_, h0, _⟩
  exact absurd h0.1 (by decide)

theorem p2Edge_pos : P2Edge 6 base6SelfLoopA base6SelfLoopA :=
  base6_alt01_fixed_point_exists.1

theorem p2Edge_neg : ¬ P2Edge 10 ((0, 0), (0, 0), (0, 0)) ((0, 0), (0, 0), (0, 0)) := by
  rintro ⟨_, ⟨_, h0, _⟩, _⟩
  exact absurd h0.1 (by decide)

theorem isClosedP2Walk_pos : IsClosedP2Walk 6 1 (fun _ => base6SelfLoopA) :=
  ⟨le_refl 1, fun _ => rfl, fun _ => base6_alt01_fixed_point_exists.1⟩

theorem isClosedP2Walk_neg : ¬ IsClosedP2Walk 10 0 (fun _ => base10SFTCycle0) := by
  intro h
  exact absurd h.1 (by decide)

theorem base10SFTCycle0_pos : base10SFTCycle0 = ((9, 8), (3, 2), (0, 0)) := rfl

theorem base10SFTCycle0_neg : base10SFTCycle0 ≠ base10SFTCycle1 := by decide

theorem base10SFTCycle1_pos : base10SFTCycle1 = ((9, 8), (3, 3), (5, 6)) := rfl

theorem base10SFTCycle1_neg : base10SFTCycle1 ≠ base10SFTCycle2 := by decide

theorem base10SFTCycle2_pos : base10SFTCycle2 = ((9, 8), (4, 4), (8, 9)) := rfl

theorem base10SFTCycle2_neg : base10SFTCycle2 ≠ base10SFTCycle3 := by decide

theorem base10SFTCycle3_pos : base10SFTCycle3 = ((9, 8), (7, 6), (7, 7)) := rfl

theorem base10SFTCycle3_neg : base10SFTCycle3 ≠ base10SFTCycle0 := by decide

theorem base10SFTCycleAt_pos : base10SFTCycleAt 4 = base10SFTCycle0 := by decide

theorem base10SFTCycleAt_neg : base10SFTCycleAt 1 ≠ base10SFTCycle0 := by decide

theorem base6SelfLoopA_pos : base6SelfLoopA = ((5, 4), (2, 1), (2, 2)) := rfl

theorem base6SelfLoopA_neg : base6SelfLoopA ≠ base6SelfLoopB := by decide

theorem base6SelfLoopB_pos : base6SelfLoopB = ((5, 4), (2, 1), (2, 3)) := rfl

theorem base6SelfLoopB_neg : base6SelfLoopB ≠ base6SelfLoopA := by decide

-- 2.5 Mod-9 charge & slope definitions (5 defs)

theorem digitSumMod9_pos : digitSumMod9 [1, 2, 3] = 6 := by decide

theorem digitSumMod9_neg : digitSumMod9 [1, 2, 3] ≠ 0 := by decide

theorem isOuterProp10_pos : KRunTemplate.IsOuterProp10 (sampleBase10OuterProp3Run 0) :=
  ⟨rfl, by decide, Or.inr ⟨rfl, rfl⟩⟩

theorem isOuterProp10_neg : ¬ KRunTemplate.IsOuterProp10 (sampleBase10Alt10 0) := by
  rintro ⟨_, hk, _⟩
  exact absurd hk (by decide)

theorem innerSlopeNat_pos : KRunTemplate.innerSlopeNat (sampleBase10OuterProp3Run 0) = 3 := by
  unfold KRunTemplate.innerSlopeNat
  have hfilt : (Finset.univ.filter (fun j : Fin (sampleBase10OuterProp3Run 0).k =>
      0 < j.1 ∧ j.1 + 1 < (sampleBase10OuterProp3Run 0).k)) = {⟨1, by decide⟩} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    dsimp [sampleBase10OuterProp3Run]
    omega
  rw [hfilt, Finset.sum_singleton]
  decide

theorem innerSlopeNat_neg : KRunTemplate.innerSlopeNat (sampleBase10OuterProp3Run 0) ≠ 0 := by
  rw [innerSlopeNat_pos]; decide

theorem innerSlopeMod9_pos : KRunTemplate.innerSlopeMod9 (sampleBase10OuterProp3Run 0) = 3 := by
  unfold KRunTemplate.innerSlopeMod9
  rw [innerSlopeNat_pos]
  decide

theorem innerSlopeMod9_neg : KRunTemplate.innerSlopeMod9 (sampleBase10OuterProp3Run 0) ≠ 0 := by
  rw [innerSlopeMod9_pos]; decide

theorem exteriorCarryChargeMod9_pos : exteriorCarryChargeMod9 11 0x665 = 3 :=
  base10_p11_p12_stream_charges_verified.2.2.2.2.1

theorem exteriorCarryChargeMod9_neg : exteriorCarryChargeMod9 11 0x665 ≠ 0 := by
  rw [exteriorCarryChargeMod9_pos]; decide

-- 2.6 Universal carry-transducer & positive controls (31 defs + 2 inductives)

theorem eqPhaseSlot_pos : eqPhaseSlot ⟨0, 1, 1⟩ ⟨0, 1, 1⟩ = true := by decide

theorem eqPhaseSlot_neg : eqPhaseSlot ⟨0, 1, 1⟩ ⟨1, 0, 0⟩ ≠ true := by decide

theorem eqPhaseSlotList_pos : eqPhaseSlotList [⟨0, 1, 1⟩] [⟨0, 1, 1⟩] = true := by decide

theorem eqPhaseSlotList_neg : eqPhaseSlotList [⟨0, 1, 1⟩] [] ≠ true := by decide

theorem stepPhasesList_pos : stepPhasesList 10 [] [] 1 2 = [((1, 2), [])] := rfl

theorem stepPhasesList_neg : stepPhasesList 10 [] [] 1 2 ≠ [] := by decide

theorem outerStep_pos :
    ⟨[⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩,
      ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩], []⟩ ∈
      outerStep 10 [false, false, false, true, false, false, false, true] true
        (outerRootState [false, false, false, true, false, false, false, true]) 1 0 := by
  decide

theorem outerStep_neg :
    outerStep 10 [true] true (outerRootState [true]) 0 0 ≠ [outerRootState [true]] := by
  decide

theorem junctionStep_pos :
    ⟨[⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 9⟩, ⟨0, 1, 0⟩,
      ⟨1, 0, 9⟩, ⟨0, 1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 0, 9⟩], [(0, 9)]⟩ ∈
      junctionStep 10 base10P11Ov 9 0 true
        (junctionRootState 10 base10P11Ov base10P11ABits 1) 0 9 := by
  decide

theorem junctionStep_neg :
    junctionStep 10 base10P11Ov 9 0 true
      (junctionRootState 10 base10P11Ov base10P11ABits 1) 9 0 ≠
      [junctionRootState 10 base10P11Ov base10P11ABits 1] := by
  decide

theorem outerRootState_pos :
    outerRootState [false, true] = ⟨[⟨0, 0, 0⟩, ⟨0, 1, 1⟩], []⟩ := by
  decide

theorem outerRootState_neg : outerRootState [true] ≠ ⟨[], []⟩ := by decide

theorem isOuterPropHit_pos : isOuterPropHit 10 [true] [⟨1, 0, 9⟩] = true := by decide

theorem isOuterPropHit_neg : isOuterPropHit 10 [true] [⟨0, 1, 1⟩] ≠ true := by decide

theorem buildSymPhasesAux_pos :
    buildSymPhasesAux 10 [true] 0 = some (0, [⟨0, 0, 0⟩]) := by
  decide

theorem buildSymPhasesAux_neg : buildSymPhasesAux 10 [true] 0 ≠ none := by decide

theorem outerSymTarget_pos :
    outerSymTarget 10 [true] 0 = some ⟨[⟨0, 0, 0⟩], []⟩ := by
  decide

theorem outerSymTarget_neg :
    outerSymTarget 10 [true] 3 ≠ some ⟨[⟨0, 0, 0⟩], []⟩ := by
  decide

theorem isOuterSymHit_pos :
    isOuterSymHit 10 [true] ⟨[⟨0, 0, 0⟩], []⟩ = true := by
  decide

theorem isOuterSymHit_neg :
    isOuterSymHit 10 [true] (outerRootState [true]) ≠ true := by
  decide

theorem isOuterAnyHit_pos :
    isOuterAnyHit 10 [true] ⟨[⟨1, 0, 9⟩], []⟩ = true := by
  decide

theorem isOuterAnyHit_neg :
    isOuterAnyHit 10 [true] (outerRootState [true]) ≠ true := by
  decide

theorem junctionRootState_pos :
    (junctionRootState 10 [true] [true] 1).fifo = [(9, 0)] := by
  decide

theorem junctionRootState_neg :
    (junctionRootState 10 [true] [true] 1).fifo ≠ [] := by
  decide

theorem stepCenterPhases_pos :
    stepCenterPhases 2 [true, true] [⟨0, 0, 1⟩, ⟨0, 1, 1⟩] [] = some [1, 0] := by
  decide

theorem stepCenterPhases_neg :
    stepCenterPhases 2 [true] [⟨0, 1, 1⟩] [] ≠ some [1] := by
  decide

theorem isCenterHit_pos :
    isCenterHit 2 [true, true] ⟨[⟨0, 0, 1⟩, ⟨0, 1, 1⟩], [(1, 0)]⟩ = true := by
  decide

theorem isCenterHit_neg :
    isCenterHit 10 base10P11Ov (junctionRootState 10 base10P11Ov base10P11ABits 2) ≠ true := by
  decide

theorem validOuterWalk_pos :
    ValidOuterWalk 10 [true] true (outerRootState [true]) [] (outerRootState [true]) :=
  ValidOuterWalk.nil true _

theorem validOuterWalk_neg :
    ¬ ValidOuterWalk 10 [true] true (outerRootState [true]) [(0, 0)] (outerRootState [true]) := by
  intro h
  cases h with
  | cons hstep _ =>
    have hemp : outerStep 10 [true] true (outerRootState [true]) 0 0 = [] := by decide
    rw [hemp] at hstep
    exact List.not_mem_nil hstep

theorem validJunctionWalk_pos :
    ValidJunctionWalk 10 [true] 9 0 true
      (junctionRootState 10 [true] [true] 1) [] (junctionRootState 10 [true] [true] 1) :=
  ValidJunctionWalk.nil true _

theorem validJunctionWalk_neg :
    ¬ ValidJunctionWalk 10 base10P11Ov 9 0 true
        (junctionRootState 10 base10P11Ov base10P11ABits 1) [(9, 0)]
        (junctionRootState 10 base10P11Ov base10P11ABits 1) := by
  intro h
  cases h with
  | cons hstep _ =>
    have hemp : junctionStep 10 base10P11Ov 9 0 true
        (junctionRootState 10 base10P11Ov base10P11ABits 1) 9 0 = [] := by decide
    rw [hemp] at hstep
    exact List.not_mem_nil hstep

theorem rotateList_pos : rotateList [1, 2, 3] 1 = [2, 3, 1] := by decide

theorem rotateList_neg : rotateList [1, 2, 3] 1 ≠ [1, 2, 3] := by decide

theorem genBitVecs_pos :
    genBitVecs 2 1 = [[false, false], [false, true], [true, false]] := by
  decide

theorem genBitVecs_neg : genBitVecs 2 1 ≠ [] := by decide

theorem boolListLe_pos : boolListLe [false, true] [true, false] = true := by decide

theorem boolListLe_neg : boolListLe [true, false] [false, true] ≠ true := by decide

theorem isCanonEndTrue_pos : isCanonEndTrue [false, true] = true := by decide

theorem isCanonEndTrue_neg : isCanonEndTrue [true, false] ≠ true := by decide

theorem canonEndTrueNecklaces_pos : canonEndTrueNecklaces 2 = [[false, true]] := by decide

theorem canonEndTrueNecklaces_neg : canonEndTrueNecklaces 1 ≠ [[true]] := by decide

theorem isAlt01BoolList_pos : isAlt01BoolList [false, true, false, true] = true := by decide

theorem isAlt01BoolList_neg : isAlt01BoolList [false, false, true] ≠ true := by decide

theorem base10P11Ov_pos : base10P11Ov.length = 11 := by decide

theorem base10P11Ov_neg : base10P11Ov.length ≠ 12 := by decide

theorem base10P11ABits_pos : base10P11ABits.length = 11 := by decide

theorem base10P11ABits_neg : base10P11ABits.length ≠ 12 := by decide

theorem base10P12Ov_pos : base10P12Ov.length = 12 := by decide

theorem base10P12Ov_neg : base10P12Ov.length ≠ 11 := by decide

theorem base10P12ABits_5a9_pos : base10P12ABits_5a9.length = 12 := by decide

theorem base10P12ABits_5a9_neg : base10P12ABits_5a9 ≠ base10P12ABits_95a := by decide

theorem base10P12ABits_95a_pos : base10P12ABits_95a.length = 12 := by decide

theorem base10P12ABits_95a_neg : base10P12ABits_95a ≠ base10P12ABits_a95 := by decide

theorem base10P12ABits_a95_pos : base10P12ABits_a95.length = 12 := by decide

theorem base10P12ABits_a95_neg : base10P12ABits_a95 ≠ base10P12ABits_5a9 := by decide

theorem seal1996Base4Template_pos : (seal1996Base4Template 0).b = 4 := rfl

theorem seal1996Base4Template_neg : (seal1996Base4Template 0).b ≠ 10 := by decide

theorem duncanBase2Template_pos : (duncanBase2Template 0).b = 2 := rfl

theorem duncanBase2Template_neg : (duncanBase2Template 0).b ≠ 10 := by decide

theorem as4Base2FourRunTemplate_pos : (as4Base2FourRunTemplate 0).b = 2 := rfl

theorem as4Base2FourRunTemplate_neg : (as4Base2FourRunTemplate 0).b ≠ 10 := by decide

/-! ## 3. Exact Kernel-Bound Hypothesis-Satisfiability Witnesses (All 26 Binder-Bearing Compared Theorems) -/

theorem krun_template_all_lychrel_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.IsLychrelTemplate p Δ)
      (m : ℕ) (_ : m ≥ T.m0) (_ : ℕ), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨duncanBase2Template m0, 4, 1, hL, m0, le_refl m0, 0, trivial⟩

theorem global_growth_identity_spec_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.Closes p Δ), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨duncanBase2Template m0, 4, 1, hL.1, hL.2.1, trivial⟩

theorem even_base_band_rigidity_fast_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.Closes p Δ) (_ : Even T.b), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨duncanBase2Template m0, 4, 1, hL.1, hL.2.1, ⟨1, rfl⟩, trivial⟩

theorem base10_non_extremal_prop_obstruction_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (hV : T.Valid) (_ : T.b = 10)
      (_ : T.runDigit ⟨0, hV.2.1⟩ +
        T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 9)
      (_ : ¬ ((T.runDigit ⟨0, hV.2.1⟩ = 0 ∧
                T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 9) ∨
              (T.runDigit ⟨0, hV.2.1⟩ = 9 ∧
                T.runDigit ⟨T.k - 1, Nat.sub_lt hV.2.1 Nat.zero_lt_one⟩ = 0))), True := by
  refine ⟨sampleBase10NonExtremal 0, 2, 1, sampleBase10NonExtremal_valid 0, rfl, rfl, ?_, trivial⟩
  dsimp [sampleBase10NonExtremal]
  decide

theorem palindromic_slope_band_rigidity_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.Closes p Δ) (_ : Even T.b)
      (_ : ∀ i : Fin T.k, T.slope i = T.slope i.rev) (_ : Fin T.k), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  exact ⟨duncanBase2Template m0, 4, 1, hL.1, hL.2.1, ⟨1, rfl⟩, fun _ => rfl, ⟨0, hL.1.2.1⟩, trivial⟩

theorem outer_zero_zero_impossible_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.Closes p Δ), True :=
  global_growth_identity_spec_nonvacuous

theorem outer_max_max_impossible_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.Closes p Δ), True :=
  global_growth_identity_spec_nonvacuous

theorem krun_alt10_induces_closed_p2_walk_spec_nonvacuous :
    ∃ (T : KRunTemplate) (r Δ M : ℕ) (_ : T.Valid) (_ : 1 ≤ r) (_ : T.Closes (2 * r) Δ)
      (_ : ∀ m ≥ M, ∀ j < r,
        stepOverflow T.b ((revAddWord T.b)^[2 * j] (T.evalWord m)) = 1 ∧
        stepOverflow T.b ((revAddWord T.b)^[2 * j + 1] (T.evalWord m)) = 0), True := by
  rcases duncanStep1_closes_and_alt10 with ⟨m0, M, hV, hCl, hov⟩
  exact ⟨duncanStep1Template m0, 2, 1, M, hV, by decide, hCl, hov, trivial⟩

theorem krun_alt01_induces_closed_p2_walk_spec_nonvacuous :
    ∃ (T : KRunTemplate) (r Δ M : ℕ) (_ : T.Valid) (_ : 1 ≤ r) (_ : T.Closes (2 * r) Δ)
      (_ : ∀ m ≥ M, ∀ j < r,
        stepOverflow T.b ((revAddWord T.b)^[2 * j] (T.evalWord m)) = 0 ∧
        stepOverflow T.b ((revAddWord T.b)^[2 * j + 1] (T.evalWord m)) = 1), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  rcases duncanBase2_alt01_stab m0 hL.1 with ⟨M, hov⟩
  exact ⟨duncanBase2Template m0, 2, 1, M, hL.1, by decide, hL.2.1, hov, trivial⟩

theorem base10_alt01_sft_four_cycle_nonvacuous :
    ∃ (r : ℕ) (γ : ℕ → P2Vert) (_ : IsClosedP2Walk 10 r γ), True := by
  refine ⟨4, base10SFTCycleAt, ⟨by decide, fun j => ?_, fun j => ?_⟩, trivial⟩
  · simp [base10SFTCycleAt]
  · obtain ⟨rem, hrem, hmod⟩ : ∃ rem < 4, j % 4 = rem := ⟨j % 4, Nat.mod_lt j (by decide), rfl⟩
    have h4 := base10_four_cycle_edges_exist
    unfold base10SFTCycleAt
    have hnext : (j + 1) % 4 = (rem + 1) % 4 := by omega
    rw [hmod, hnext]
    interval_cases rem
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2

theorem base10_alt01_eight_dvd_period_obstruction_nonvacuous :
    ∃ (T : KRunTemplate) (r Δ M : ℕ) (_ : T.Valid) (_ : T.b = 10) (_ : 1 ≤ r)
      (_ : ¬ (4 ∣ r ∧ 8 ∣ 2 * r))
      (_ : (∀ m ≥ M, ∀ j < r,
              stepOverflow 10 ((revAddWord 10)^[2 * j] (T.evalWord m)) = 1 ∧
              stepOverflow 10 ((revAddWord 10)^[2 * j + 1] (T.evalWord m)) = 0) ∨
           (∀ m ≥ M, ∀ j < r,
              stepOverflow 10 ((revAddWord 10)^[2 * j] (T.evalWord m)) = 0 ∧
              stepOverflow 10 ((revAddWord 10)^[2 * j + 1] (T.evalWord m)) = 1)), True := by
  rcases sampleBase10Alt10_ov_stab with ⟨M, hM⟩
  refine ⟨sampleBase10Alt10 0, 1, 1, M, sampleBase10Alt10_valid 0, rfl, le_refl 1,
    by decide, Or.inl ?_, trivial⟩
  intro m hm j hj
  have hj0 : j = 0 := by omega
  subst hj0
  exact hM m hm

theorem base6_alt01_closed_walk_every_r_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨1, le_refl 1, trivial⟩

theorem mod9_charge_quantization_obstruction_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.IsOuterProp10)
      (_ : ((2 : ZMod 9) ^ p - 1) * digitSumMod9 (T.evalWord T.m0) ≠
        T.innerSlopeMod9 * (Δ : ZMod 9)), True := by
  refine ⟨sampleBase10OuterProp3Run 0, 6, 1, sampleBase10OuterProp3Run_valid 0,
    isOuterProp10_pos, ?_, trivial⟩
  rw [innerSlopeMod9_pos]
  decide

theorem mod9_slope_quantization_obstruction_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.IsOuterProp10)
      (_ : ((2 : ZMod 9) ^ p - 1) * T.innerSlopeMod9 ≠ 0 ∨
           ((2 ^ p - 1) * T.innerSlopeNat) % 9 ≠ 0), True := by
  refine ⟨sampleBase10OuterProp3Run 0, 1, 1, sampleBase10OuterProp3Run_valid 0,
    isOuterProp10_pos, Or.inl ?_, trivial⟩
  rw [innerSlopeMod9_pos]
  decide

theorem mod9_inner_slope_nonzero_obstruction_of_odd_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.IsOuterProp10) (_ : Odd p)
      (_ : T.innerSlopeMod9 ≠ 0 ∨ T.innerSlopeNat % 9 ≠ 0), True :=
  ⟨sampleBase10OuterProp3Run 0, 1, 1, sampleBase10OuterProp3Run_valid 0,
    isOuterProp10_pos, ⟨0, rfl⟩, Or.inl innerSlopeMod9_neg, trivial⟩

theorem mod9_slope_mul_delta_nonzero_obstruction_of_six_dvd_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.IsOuterProp10) (_ : 6 ∣ p)
      (_ : T.innerSlopeMod9 * (Δ : ZMod 9) ≠ 0 ∨ (T.innerSlopeNat * Δ) % 9 ≠ 0), True := by
  refine ⟨sampleBase10OuterProp3Run 0, 6, 1, sampleBase10OuterProp3Run_valid 0,
    isOuterProp10_pos, dvd_refl 6, Or.inl ?_, trivial⟩
  rw [innerSlopeMod9_pos]
  decide

theorem three_run_central_digit_obstruction_of_six_dvd_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.IsOuterProp10)
      (hk3 : T.k = 3) (_ : 6 ∣ p)
      (_ : Nat.Coprime (T.slope ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.le_of_eq hk3.symm)⟩ * Δ) 9)
      (_ : T.runDigit ⟨1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (Nat.le_of_eq hk3.symm)⟩ ∈
        ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ)), True := by
  refine ⟨sampleBase10OuterProp3Run 0, 6, 1, sampleBase10OuterProp3Run_valid 0,
    isOuterProp10_pos, rfl, dvd_refl 6, ?_, ?_, trivial⟩
  · dsimp [sampleBase10OuterProp3Run]; decide
  · simp [sampleBase10OuterProp3Run]

theorem base10_two_lambda_gt_period_obstruction_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ M : ℕ) (lam : ℕ → ℕ) (_ : T.Valid) (_ : T.b = 10)
      (_ : ∀ m ≥ M, ∀ t < p,
        stepOverflow 10 ((revAddWord 10)^[t] (T.evalWord m)) = lam t)
      (_ : p < 2 * (∑ t ∈ Finset.range p, lam t) ∨
           p < 2 * ((∑ j : Fin T.k, T.slope j) * Δ)), True := by
  rcases sampleBase10Alt10_ov_stab with ⟨M, hM⟩
  refine ⟨sampleBase10Alt10 0, 1, 1, M, fun _ => 1, sampleBase10Alt10_valid 0, rfl, ?_,
    Or.inl (by simp), trivial⟩
  intro m hm t ht
  have ht0 : t = 0 := by omega
  subst ht0
  exact (hM m hm).1

theorem base10_no_krun_period_1_nonvacuous :
    ∃ (T : KRunTemplate) (_ : ℕ) (_ : T.Valid) (_ : T.b = 10), True :=
  ⟨sampleBase10Alt10 0, 1, sampleBase10Alt10_valid 0, rfl, trivial⟩

theorem outer_rotation_soundness_spec_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ M : ℕ) (lam : ℕ → ℕ)
      (_ : T.Valid) (_ : T.Closes p Δ) (_ : Even T.b)
      (_ : ∀ m ≥ M, ∀ t < p,
        stepOverflow T.b ((revAddWord T.b)^[t] (T.evalWord m)) = lam t)
      (rot : ℕ) (_ : rot < p), True := by
  rcases duncan_base2_tworun_lychrel with ⟨m0, hL⟩
  rcases duncanBase2_alt01_stab m0 hL.1 with ⟨M, hov⟩
  refine ⟨duncanBase2Template m0, 4, 1, M, fun t => t % 2, hL.1, hL.2.1, ⟨1, rfl⟩, ?_,
    0, by decide, trivial⟩
  intro m hm t ht
  have hb : (duncanBase2Template m0).b = 2 := rfl
  rw [hb]
  interval_cases t
  · exact (hov m hm 0 (by decide)).1
  · exact (hov m hm 0 (by decide)).2
  · exact (hov m hm 1 (by decide)).1
  · exact (hov m hm 1 (by decide)).2

theorem base10_no_krun_small_tree_periods_nogo_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.b = 10)
      (_ : p ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10, 13} : Finset ℕ)), True :=
  ⟨sampleBase10Alt10 0, 1, 1, sampleBase10Alt10_valid 0, rfl, by simp, trivial⟩

theorem base10_p8_non_alt01_outer_empty_nonvacuous :
    ∃ (ov : List Bool) (_ : ov ∈ canonEndTrueNecklaces 8) (_ : isAlt01BoolList ov = false)
      (cols : List (ℕ × ℕ)) (stEnd : TransducerState) (_ : cols ≠ [])
      (_ : ValidOuterWalk 10 ov true (outerRootState ov) cols stEnd), True :=
  ⟨[false, false, false, true, false, false, false, true], by decide, by decide, [(1, 0)],
    ⟨[⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩,
      ⟨0, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨1, 0, 0⟩], []⟩,
    by decide, ValidOuterWalk.cons outerStep_pos (ValidOuterWalk.nil false _), trivial⟩

theorem slope_budget_p11_lambda4_nonvacuous :
    ∃ (k Δ : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ Δ) (slope : Fin k → ℕ)
      (_ : ∀ j, 1 ≤ slope j) (_ : (∑ j : Fin k, slope j) * Δ = 4), True :=
  ⟨4, 1, by decide, le_refl 1, fun _ => 1, fun _ => le_refl 1, by simp, trivial⟩

theorem slope_budget_p12_lambda3_nonvacuous :
    ∃ (k Δ : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ Δ) (slope : Fin k → ℕ)
      (_ : ∀ j, 1 ≤ slope j) (_ : (∑ j : Fin k, slope j) * Δ = 3), True :=
  ⟨3, 1, by decide, le_refl 1, fun _ => 1, fun _ => le_refl 1, by simp, trivial⟩

theorem base10_p11_0x665_no_long_junction_walk_nonvacuous :
    ∃ (cols : List (ℕ × ℕ)) (_ : TransducerState) (_ : 5 ≤ cols.length), True :=
  ⟨[(0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], ⟨[], []⟩, by decide, trivial⟩

theorem base10_p12_streams_no_long_junction_walk_nonvacuous :
    ∃ (aBits : List Bool)
      (_ : aBits ∈ ([base10P12ABits_5a9, base10P12ABits_95a, base10P12ABits_a95] : List (List Bool)))
      (cols : List (ℕ × ℕ)) (_ : TransducerState) (_ : 4 ≤ cols.length), True :=
  ⟨base10P12ABits_5a9, by decide, [(0, 0), (0, 0), (0, 0), (0, 0)], ⟨[], []⟩, by decide, trivial⟩

/-- Cited-hypothesis hypothesis-satisfiability witness for `base10_no_krun_template_le_15_nogo`
(`HighStateAutomatonCerts10Spec` is taken on citation as `external_compute_scale`). -/
theorem base10_no_krun_template_le_15_nogo_nonvacuous :
    ∃ (T : KRunTemplate) (p Δ : ℕ) (_ : T.Valid) (_ : T.b = 10) (_ : p ≤ 15), True :=
  ⟨sampleBase10Alt10 0, 15, 1, sampleBase10Alt10_valid 0, rfl, by decide, trivial⟩

end LychrelBase10NoGo.Sanity
