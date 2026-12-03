/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import LychrelBase10NoGo

/-!
# Axiom Verification Audit for `LychrelBase10NoGo`

Prints the Lean 4 kernel axioms used by every public theorem and lemma in
`LychrelBase10NoGo` (`BandRigidity`, `SpaceTimeSFT`, `ModNineCharge`,
`AllWidthObstruction`, and `MainTheorems`). A clean audit must show ONLY
Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) —
NEVER `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom axiom.
-/

-- 1. Unfolded k-Run Templates, Lemma 2.1, Theorem 1 (Even-Base Band Rigidity), Shadow as4 SCCs & Theorem 2a (BandRigidity.lean) (112 declarations)
#print axioms LychrelBase10NoGo.IsLychrelNat.no_pal_pos
#print axioms LychrelBase10NoGo.ValidMSB.validLSB_reverse
#print axioms LychrelBase10NoGo.digits_ofDigits_validLSB
#print axioms LychrelBase10NoGo.digits_ofDigitsMSB
#print axioms LychrelBase10NoGo.revNat_ofDigitsMSB
#print axioms LychrelBase10NoGo.isPalindromeNat_ofDigitsMSB
#print axioms LychrelBase10NoGo.ofDigitsMSB_inj
#print axioms LychrelBase10NoGo.ofDigits_append
#print axioms LychrelBase10NoGo.ofDigits_lt_pow_length
#print axioms LychrelBase10NoGo.pow_length_sub_one_le_ofDigitsMSB
#print axioms LychrelBase10NoGo.ofDigits_addLSBAux
#print axioms LychrelBase10NoGo.addLSBAux_length
#print axioms LychrelBase10NoGo.addLSBAux_digits_lt
#print axioms LychrelBase10NoGo.addLSBAux_carry_le
#print axioms LychrelBase10NoGo.addLSBAux_append
#print axioms LychrelBase10NoGo.stepOverflow_le_one
#print axioms LychrelBase10NoGo.revAddWord_length
#print axioms LychrelBase10NoGo.ofDigitsMSB_revAddWord
#print axioms LychrelBase10NoGo.revAddWord_valid
#print axioms LychrelBase10NoGo.revAddWord_iterate_valid
#print axioms LychrelBase10NoGo.revAddStep_iterate_ofDigitsMSB
#print axioms LychrelBase10NoGo.revAddWord_iterate_length
#print axioms LychrelBase10NoGo.symDigitMap_lt
#print axioms LychrelBase10NoGo.steadyPairDigit_comm
#print axioms LychrelBase10NoGo.steadyPairDigit_lt
#print axioms LychrelBase10NoGo.steadyPairDigit_self_eq_symDigitMap
#print axioms LychrelBase10NoGo.prop_column_div_mod
#print axioms LychrelBase10NoGo.addLSBAux_replicate_prop
#print axioms LychrelBase10NoGo.addLSBAux_replicate_absorb
#print axioms LychrelBase10NoGo.addLSBAux_replicate_gen
#print axioms LychrelBase10NoGo.Seg.WellFormed.semiWF
#print axioms LychrelBase10NoGo.Seg.WellFormed.lenInt_ge_of_thresh
#print axioms LychrelBase10NoGo.Seg.SemiWF.lenInt_nonneg_of_semiWF
#print axioms LychrelBase10NoGo.evalSegs_append
#print axioms LychrelBase10NoGo.evalSegs_reverse
#print axioms LychrelBase10NoGo.totalSlope_append
#print axioms LychrelBase10NoGo.totalConst_append
#print axioms LychrelBase10NoGo.totalSlope_reverse
#print axioms LychrelBase10NoGo.totalConst_reverse
#print axioms LychrelBase10NoGo.slopeProfile_length
#print axioms LychrelBase10NoGo.slopeProfile_append
#print axioms LychrelBase10NoGo.slopeProfile_reverse
#print axioms LychrelBase10NoGo.firstGrow_eq_slopeProfile_head?
#print axioms LychrelBase10NoGo.lastGrow_eq_slopeProfile_getLast?
#print axioms LychrelBase10NoGo.evalSegs_shiftSegs
#print axioms LychrelBase10NoGo.totalSlope_shiftSegs
#print axioms LychrelBase10NoGo.totalConst_shiftSegs
#print axioms LychrelBase10NoGo.slopeProfile_shiftSegs
#print axioms LychrelBase10NoGo.evalSegs_length_int
#print axioms LychrelBase10NoGo.shiftSegs_adjDistinct
#print axioms LychrelBase10NoGo.shiftSegs_canonical
#print axioms LychrelBase10NoGo.insertSeg_canonical
#print axioms LychrelBase10NoGo.coalesceSegs_canonical
#print axioms LychrelBase10NoGo.coalesceSegs_totalSlope
#print axioms LychrelBase10NoGo.coalesceSegs_totalConst
#print axioms LychrelBase10NoGo.slopeProfile_insertSeg
#print axioms LychrelBase10NoGo.slopeProfile_coalesceSegs
#print axioms LychrelBase10NoGo.evalSegs_insertSeg
#print axioms LychrelBase10NoGo.evalSegs_coalesceSegs
#print axioms LychrelBase10NoGo.leadCount_replicate_append
#print axioms LychrelBase10NoGo.head_and_leadCount_canonical
#print axioms LychrelBase10NoGo.canonicalWord_unique
#print axioms LychrelBase10NoGo.PairedSeg.WellFormed.lenInt_ge_of_thresh
#print axioms LychrelBase10NoGo.zip_replicate_replicate
#print axioms LychrelBase10NoGo.forall₂_append_aux
#print axioms LychrelBase10NoGo.forall₂_reverse_aux
#print axioms LychrelBase10NoGo.zip_reverse_eq
#print axioms LychrelBase10NoGo.nonEmpty_wellFormed_total_ne_zero
#print axioms LychrelBase10NoGo.coRefine_spec
#print axioms LychrelBase10NoGo.symAddOne_spec
#print axioms LychrelBase10NoGo.forall₂_replicate_steadyPairDigit
#print axioms LychrelBase10NoGo.symAddPaired_spec
#print axioms LychrelBase10NoGo.symRevAddStep_spec
#print axioms LychrelBase10NoGo.symWordIter_succ
#print axioms LychrelBase10NoGo.head?_getD_eq_getElem_zero
#print axioms LychrelBase10NoGo.symWordIter_spec
#print axioms LychrelBase10NoGo.evalSegs_blockToSegs
#print axioms LychrelBase10NoGo.totalSlope_blockToSegs
#print axioms LychrelBase10NoGo.slopeProfile_blockToSegs
#print axioms LychrelBase10NoGo.blockToSegs_semiWF
#print axioms LychrelBase10NoGo.KRunTemplate.all_lychrel
#print axioms LychrelBase10NoGo.buildTemplateSegs_semiWF
#print axioms LychrelBase10NoGo.buildTemplateSegs_totalSlope
#print axioms LychrelBase10NoGo.buildTemplateSegs_firstGrow
#print axioms LychrelBase10NoGo.buildTemplateSegs_lastGrow
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.rawSegs_semiWF
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.canonSegs_canonical
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.totalSlope_canonSegs
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.totalSlope_pos
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.symWordIter_eq_shiftSegs
#print axioms LychrelBase10NoGo.global_growth_identity
#print axioms LychrelBase10NoGo.even_base_pair_orbit_dichotomy
#print axioms LychrelBase10NoGo.forall₂_zip_getElem
#print axioms LychrelBase10NoGo.KRunTemplate.Valid.outerDigits_zero
#print axioms LychrelBase10NoGo.even_base_band_rigidity
#print axioms LychrelBase10NoGo.base10_non_extremal_prop_impossible
#print axioms LychrelBase10NoGo.all_slope_band_rigidity
#print axioms LychrelBase10NoGo.buildTemplateSegs_slopeProfile_getElem
#print axioms LychrelBase10NoGo.getElem_of_eq
#print axioms LychrelBase10NoGo.getElem_of_idx_eq
#print axioms LychrelBase10NoGo.palindromic_slope_band_rigidity
#print axioms LychrelBase10NoGo.base10_symDigitMap_orbits
#print axioms LychrelBase10NoGo.succPairs10_eq_stepRunVecBool
#print axioms LychrelBase10NoGo.base10_two_run_sccs_verified
#print axioms LychrelBase10NoGo.base10_four_run_sccs_verified
#print axioms LychrelBase10NoGo.outer_window_lsb_identity
#print axioms LychrelBase10NoGo.no_constant_window_carry_zero_or_one
#print axioms LychrelBase10NoGo.take_evalSegs_stabilizes_and_band
#print axioms LychrelBase10NoGo.addLSBAux_last_carry_zero
#print axioms LychrelBase10NoGo.addLSBAux_last_two_carry_one
#print axioms LychrelBase10NoGo.outer_zero_zero_impossible
#print axioms LychrelBase10NoGo.outer_max_max_impossible

-- 2. Theorem 2: Space-Time SFT Period-8 Quantization of (01)^r in Base 10 vs Base 6 (SpaceTimeSFT.lean) (34 declarations)
#print axioms LychrelBase10NoGo.mem_step2PhaseList_iff
#print axioms LychrelBase10NoGo.carryAt_zero
#print axioms LychrelBase10NoGo.carryAt_length
#print axioms LychrelBase10NoGo.carryAt_le_one
#print axioms LychrelBase10NoGo.getD_eq_getElem_of_lt
#print axioms LychrelBase10NoGo.addLSBAux_column_spec
#print axioms LychrelBase10NoGo.msbCarry_zero
#print axioms LychrelBase10NoGo.msbCarry_le_one
#print axioms LychrelBase10NoGo.revAddWord_column_laws
#print axioms LychrelBase10NoGo.two_step_block_p2Edge
#print axioms LychrelBase10NoGo.trajectory_alt10_induces_closed_p2_walk
#print axioms LychrelBase10NoGo.krun_alt10_induces_closed_p2_walk
#print axioms LychrelBase10NoGo.krun_alt01_induces_closed_p2_walk
#print axioms LychrelBase10NoGo.closed_walk_rank_const
#print axioms LychrelBase10NoGo.eqTau2Phase_iff
#print axioms LychrelBase10NoGo.fastDivMod10SFT_eq
#print axioms LychrelBase10NoGo.mem_step2PhaseFast10_of_rel
#print axioms LychrelBase10NoGo.eqP2Vert_iff
#print axioms LychrelBase10NoGo.base10_p0_p1_lyapunov_verified
#print axioms LychrelBase10NoGo.base10_p2_lyapunov_verified
#print axioms LychrelBase10NoGo.eqPairNat_iff
#print axioms LychrelBase10NoGo.p2Edge_of_hasP2EdgeBool
#print axioms LychrelBase10NoGo.base10_four_cycle_edges_exist
#print axioms LychrelBase10NoGo.coreP0Edges_tau_bounds_bool
#print axioms LychrelBase10NoGo.coreP1Edges_tau_bounds_bool
#print axioms LychrelBase10NoGo.mem_coreP0Edges_bounds
#print axioms LychrelBase10NoGo.mem_coreP1Edges_bounds
#print axioms LychrelBase10NoGo.p0_lyapunov_step
#print axioms LychrelBase10NoGo.p1_lyapunov_step
#print axioms LychrelBase10NoGo.p2_lyapunov_step
#print axioms LychrelBase10NoGo.base10_alt01_sft_four_cycle
#print axioms LychrelBase10NoGo.base10_alt01_eight_dvd_period
#print axioms LychrelBase10NoGo.base6_alt01_fixed_point_exists
#print axioms LychrelBase10NoGo.base6_alt01_closed_walk_every_r

-- 3. Theorem 3: Mod-9 Inner-Block Charge & Slope Quantization (ModNineCharge.lean) (25 declarations)
#print axioms LychrelBase10NoGo.ten_cast_zmod9
#print axioms LychrelBase10NoGo.nine_cast_zmod9
#print axioms LychrelBase10NoGo.ofDigits_ten_zmod9
#print axioms LychrelBase10NoGo.ofDigitsMSB_ten_zmod9
#print axioms LychrelBase10NoGo.digitSumMod9_append
#print axioms LychrelBase10NoGo.digitSumMod9_replicate
#print axioms LychrelBase10NoGo.revNat_ten_zmod9
#print axioms LychrelBase10NoGo.revAddStep_ten_zmod9
#print axioms LychrelBase10NoGo.revAddStep_ten_iterate_zmod9
#print axioms LychrelBase10NoGo.KRunTemplate.IsOuterProp10.of_outer_sum_nine
#print axioms LychrelBase10NoGo.evalSegs_blockToSegs_indep
#print axioms LychrelBase10NoGo.digitSumMod9_buildTemplateSegs
#print axioms LychrelBase10NoGo.KRunTemplate.IsOuterProp10.sum_slope_eq_innerSlopeMod9
#print axioms LychrelBase10NoGo.outerProp10_evalNat_zmod9
#print axioms LychrelBase10NoGo.mod9_charge_quantization
#print axioms LychrelBase10NoGo.mod9_slope_quantization
#print axioms LychrelBase10NoGo.mod9_slope_quantization_nat
#print axioms LychrelBase10NoGo.two_pow_six_zmod9
#print axioms LychrelBase10NoGo.two_pow_sub_one_isUnit_of_odd
#print axioms LychrelBase10NoGo.mod9_inner_slope_zero_of_odd
#print axioms LychrelBase10NoGo.two_pow_eq_one_of_six_dvd
#print axioms LychrelBase10NoGo.mod9_slope_mul_delta_zero_of_six_dvd
#print axioms LychrelBase10NoGo.isUnit_zmod9_of_coprime
#print axioms LychrelBase10NoGo.three_run_central_digit_forced_extremal_of_six_dvd
#print axioms LychrelBase10NoGo.base10_p11_p12_stream_charges_verified

-- 4. Theorem 4 & Shadow as4: Universal Carry-Transducer Semantics & All-Width 1 <= p <= 15 Obstruction (AllWidthObstruction.lean) (55 declarations)
#print axioms LychrelBase10NoGo.eqPhaseSlot_iff
#print axioms LychrelBase10NoGo.eqPhaseSlotList_iff
#print axioms LychrelBase10NoGo.ValidOuterWalk.append
#print axioms LychrelBase10NoGo.ValidJunctionWalk.append
#print axioms LychrelBase10NoGo.stepPhasesList_last_true_hi
#print axioms LychrelBase10NoGo.stepPhasesList_length
#print axioms LychrelBase10NoGo.divMod10Match_eq
#print axioms LychrelBase10NoGo.allFin10_iff
#print axioms LychrelBase10NoGo.mem_matchPhases10_iff
#print axioms LychrelBase10NoGo.symTgts10_any_eq
#print axioms LychrelBase10NoGo.outerTreeSkipList10_sound
#print axioms LychrelBase10NoGo.junctionTreeEndTrueFast10_no_long_walk
#print axioms LychrelBase10NoGo.col0Pot10_step_verified
#print axioms LychrelBase10NoGo.col0Pot10_step_ineq
#print axioms LychrelBase10NoGo.base10_two_lambda_le_period
#print axioms LychrelBase10NoGo.base10_no_krun_period_1
#print axioms LychrelBase10NoGo.stepPhasesList_traj
#print axioms LychrelBase10NoGo.rotateList_length
#print axioms LychrelBase10NoGo.outer_rotation_soundness_strong
#print axioms LychrelBase10NoGo.outer_rotation_soundness
#print axioms LychrelBase10NoGo.mem_genBitVecs
#print axioms LychrelBase10NoGo.allBitVecs_true_of_count
#print axioms LychrelBase10NoGo.eqBoolList_iff
#print axioms LychrelBase10NoGo.boolListLe_refl
#print axioms LychrelBase10NoGo.boolListLe_total
#print axioms LychrelBase10NoGo.boolListLe_trans
#print axioms LychrelBase10NoGo.rotateList_add
#print axioms LychrelBase10NoGo.rotateList_count_true
#print axioms LychrelBase10NoGo.exists_canonEndTrue_rotation
#print axioms LychrelBase10NoGo.base10_outer_empty_p2_to_p7
#print axioms LychrelBase10NoGo.base10_outer_empty_p9_all
#print axioms LychrelBase10NoGo.base10_outer_empty_p10
#print axioms LychrelBase10NoGo.base10_outer_empty_p13_all
#print axioms LychrelBase10NoGo.allBitVecs_empty_sound
#print axioms LychrelBase10NoGo.base10_no_krun_small_tree_periods
#print axioms LychrelBase10NoGo.base10_p8_non_alt01_checked
#print axioms LychrelBase10NoGo.base10_p8_non_alt01_outer_empty
#print axioms LychrelBase10NoGo.stepDetPhase10_mem
#print axioms LychrelBase10NoGo.replayDetWitness10_sound
#print axioms LychrelBase10NoGo.base10_p11_p12_outer_witnesses_verified
#print axioms LychrelBase10NoGo.jEndRootHi10_combine
#print axioms LychrelBase10NoGo.base10_p11_p12_junction_trees_verified
#print axioms LychrelBase10NoGo.slope_budget_p11_lambda4
#print axioms LychrelBase10NoGo.slope_budget_p12_lambda3
#print axioms LychrelBase10NoGo.coRefineFuel_eq
#print axioms LychrelBase10NoGo.coalesceSegsB_eq
#print axioms LychrelBase10NoGo.symAddPairedB_eq
#print axioms LychrelBase10NoGo.eqSegList_iff
#print axioms LychrelBase10NoGo.symWordIterFast_eq
#print axioms LychrelBase10NoGo.seal_1996_base4_cycle2_verified
#print axioms LychrelBase10NoGo.duncan_base2_tworun_verified
#print axioms LychrelBase10NoGo.as4_base2_fourrun_zerodrift_verified
#print axioms LychrelBase10NoGo.base10_p11_0x665_no_junction_walk
#print axioms LychrelBase10NoGo.base10_p12_streams_no_junction_walk
#print axioms LychrelBase10NoGo.base10_no_krun_template_le_15

-- 5. Clean Statement-Layer Main Theorems & Upgraded Concrete Positive Controls (MainTheorems.lean) (22 declarations)
#print axioms LychrelBase10NoGo.krun_template_all_lychrel
#print axioms LychrelBase10NoGo.global_growth_identity_spec
#print axioms LychrelBase10NoGo.even_base_band_rigidity_fast
#print axioms LychrelBase10NoGo.base10_non_extremal_prop_obstruction
#print axioms LychrelBase10NoGo.krun_alt10_induces_closed_p2_walk_spec
#print axioms LychrelBase10NoGo.krun_alt01_induces_closed_p2_walk_spec
#print axioms LychrelBase10NoGo.base10_alt01_eight_dvd_period_obstruction
#print axioms LychrelBase10NoGo.mod9_charge_quantization_obstruction
#print axioms LychrelBase10NoGo.mod9_slope_quantization_obstruction
#print axioms LychrelBase10NoGo.mod9_inner_slope_nonzero_obstruction_of_odd
#print axioms LychrelBase10NoGo.mod9_slope_mul_delta_nonzero_obstruction_of_six_dvd
#print axioms LychrelBase10NoGo.three_run_central_digit_obstruction_of_six_dvd
#print axioms LychrelBase10NoGo.base10_two_lambda_gt_period_obstruction
#print axioms LychrelBase10NoGo.outer_rotation_soundness_spec
#print axioms LychrelBase10NoGo.base10_no_krun_small_tree_periods_nogo
#print axioms LychrelBase10NoGo.base10_p11_p12_outer_witnesses_exist
#print axioms LychrelBase10NoGo.base10_p11_0x665_no_long_junction_walk
#print axioms LychrelBase10NoGo.base10_p12_streams_no_long_junction_walk
#print axioms LychrelBase10NoGo.base10_no_krun_template_le_15_nogo
#print axioms LychrelBase10NoGo.duncan_base2_tworun_lychrel
#print axioms LychrelBase10NoGo.seal_1996_base4_cycle2_closes
#print axioms LychrelBase10NoGo.as4_base2_fourrun_zerodrift_closes
