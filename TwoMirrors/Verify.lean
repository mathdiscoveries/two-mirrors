/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import TwoMirrors

/-!
# Unified Pure-Kernel Axiom Verification Audit for `TwoMirrors` (Draft 2)

Prints the Lean 4 kernel axioms for 347 explicitly listed public theorem and
lemma queries: one `#print axioms` for each public `theorem` / `lemma` declared
in the 12 `TwoMirrors.*` modules of the `TwoMirrors` import closure (`Defs`,
`PellGate`, `Neighbours`, `MaxLean`, and the `MaxLean*` modules it imports;
`MaxLeanMeanderEngine` declares none). The list below groups 341 queries by
source module and puts the 6 bijection inverse lemmas (2 each from `Defs`,
`Neighbours` and `MaxLeanMeander`) in a final group. Not queried here: private
helper lemmas, the theorems of `TwoMirrors/Sanity.lean` (which imports
`TwoMirrors` and sits outside this closure), and the Palomar `Challenge.lean` /
`Solution.lean` pair. A clean audit must show standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`) — zero custom or non-standard
axioms (NEVER `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).
-/

-- TwoMirrors/Defs.lean (35 declarations)
#print axioms TwoMirrors.sqrt_eq_iff_mem_sq_block
#print axioms TwoMirrors.mirrorA_eq_of_mem_block
#print axioms TwoMirrors.mirrorA_mem_block
#print axioms TwoMirrors.sqrt_mirrorA
#print axioms TwoMirrors.mirrorA_involutive
#print axioms TwoMirrors.mirrorA_lt_sq_iff
#print axioms TwoMirrors.mirrorA_fixed_iff_pronic
#print axioms TwoMirrors.sqrt_div_two_eq_iff_mem_dbl_block
#print axioms TwoMirrors.mirrorD_eq_of_mem_block
#print axioms TwoMirrors.mirrorD_mem_block
#print axioms TwoMirrors.sqrt_div_two_mirrorD
#print axioms TwoMirrors.mirrorD_involutive
#print axioms TwoMirrors.mirrorD_lt_dbl_sq_iff
#print axioms TwoMirrors.mirrorD_no_fixed
#print axioms TwoMirrors.no_exact_walls
#print axioms TwoMirrors.fEquiv_apply
#print axioms TwoMirrors.fEquiv_symm_apply
#print axioms TwoMirrors.fEquiv_inv_apply
#print axioms TwoMirrors.fEquiv_pow_apply
#print axioms TwoMirrors.fEquiv_zpow_natCast
#print axioms TwoMirrors.mirrorA_conj_f
#print axioms TwoMirrors.mirrorA_conj_fInv
#print axioms TwoMirrors.mirrorA_zpow
#print axioms TwoMirrors.f_sub_mod_four
#print axioms TwoMirrors.f_no_fixed
#print axioms TwoMirrors.f_iterate_sub_mod_four
#print axioms TwoMirrors.cycle_length_dvd_four
#print axioms TwoMirrors.periodic_of_bdd_orbit
#print axioms TwoMirrors.isqrtAux_eq_sqrt
#print axioms TwoMirrors.mirrorAFast_eq
#print axioms TwoMirrors.mirrorDFast_eq
#print axioms TwoMirrors.fFast_eq
#print axioms TwoMirrors.checkOrbitFast_sound
#print axioms TwoMirrors.mirrorA_examples
#print axioms TwoMirrors.mirrorD_examples

-- TwoMirrors/PellGate.lean (41 declarations)
#print axioms TwoMirrors.pellS_zero
#print axioms TwoMirrors.pellM_zero
#print axioms TwoMirrors.pellS_succ
#print axioms TwoMirrors.pellM_succ
#print axioms TwoMirrors.pellS_pos
#print axioms TwoMirrors.pellM_pos
#print axioms TwoMirrors.pell_eq
#print axioms TwoMirrors.pell_eq_pm_one
#print axioms TwoMirrors.pellG_strictMono
#print axioms TwoMirrors.exists_pellG_gt
#print axioms TwoMirrors.pellG_values
#print axioms TwoMirrors.isPeriodic_of_zpow
#print axioms TwoMirrors.isPeriodic_iff_of_zpow
#print axioms TwoMirrors.pell_gate_case_pos
#print axioms TwoMirrors.pell_gate_case_neg
#print axioms TwoMirrors.pell_gate_lemma
#print axioms TwoMirrors.orbit_separated_by_pell_gate
#print axioms TwoMirrors.mem_pell_gate_orbit_of_not_periodic
#print axioms TwoMirrors.at_most_one_infinite_orbit
#print axioms TwoMirrors.all_below_periodic_iff_gate_periodic
#print axioms TwoMirrors.all_periodic_iff_all_pellG_periodic
#print axioms TwoMirrors.altStep_zero
#print axioms TwoMirrors.altStep_even
#print axioms TwoMirrors.altStep_odd
#print axioms TwoMirrors.pronic_pairs_iff_periodic
#print axioms TwoMirrors.not_periodic_mirrorA
#print axioms TwoMirrors.infinite_orbit_has_unique_pronic
#print axioms TwoMirrors.at_most_one_unpaired_pronic
#print axioms TwoMirrors.all_periodic_iff_every_pronic_pairs
#print axioms TwoMirrors.f_iter_4_one
#print axioms TwoMirrors.f_iter_28_eight
#print axioms TwoMirrors.f_iter_28_49
#print axioms TwoMirrors.f_iter_128_288
#print axioms TwoMirrors.f_iter_92_1681
#print axioms TwoMirrors.isPeriodic_pellG_0
#print axioms TwoMirrors.isPeriodic_pellG_1
#print axioms TwoMirrors.isPeriodic_pellG_2
#print axioms TwoMirrors.isPeriodic_pellG_3
#print axioms TwoMirrors.isPeriodic_pellG_4
#print axioms TwoMirrors.all_periodic_lt_288
#print axioms TwoMirrors.all_periodic_lt_1681

-- TwoMirrors/Neighbours.lean (30 declarations)
#print axioms TwoMirrors.pell_product_identity
#print axioms TwoMirrors.pell_level_four_cycle
#print axioms TwoMirrors.pellG_four_cycle
#print axioms TwoMirrors.pellG_four_cycle_full
#print axioms TwoMirrors.pell_four_cycle_g8
#print axioms TwoMirrors.two_mul_tri
#print axioms TwoMirrors.tri_succ
#print axioms TwoMirrors.tri_strictMono
#print axioms TwoMirrors.triIdx_eq_iff
#print axioms TwoMirrors.mirrorB_eq_of_mem_block
#print axioms TwoMirrors.mirrorB_mem_block
#print axioms TwoMirrors.mirrorB_involutive
#print axioms TwoMirrors.mirrorB_lt_tri_iff
#print axioms TwoMirrors.sqTri_eq
#print axioms TwoMirrors.exists_sqTri_gt
#print axioms TwoMirrors.triangular_all_periodic
#print axioms TwoMirrors.pronicIdx_eq_iff
#print axioms TwoMirrors.mirrorC_eq_of_mem_block
#print axioms TwoMirrors.mirrorC_mem_block
#print axioms TwoMirrors.mirrorC_involutive
#print axioms TwoMirrors.mirrorA_mirrorC_formula
#print axioms TwoMirrors.pronicPhi_step
#print axioms TwoMirrors.pronicPhi_iterate
#print axioms TwoMirrors.pronic_no_periodic
#print axioms TwoMirrors.sqrt_div_four_eq_iff
#print axioms TwoMirrors.mirror4_eq_of_mem_block
#print axioms TwoMirrors.mirror4_mem_block
#print axioms TwoMirrors.mirror4_involutive
#print axioms TwoMirrors.mirror4_lt_quad_sq_iff
#print axioms TwoMirrors.quadSquare_all_periodic

-- TwoMirrors/MaxLeanMeander.lean (50 declarations)
#print axioms TwoMirrors.mNatMin_eq
#print axioms TwoMirrors.mBlockBeq_eq
#print axioms TwoMirrors.mBlockListBeq_eq
#print axioms TwoMirrors.optGateBeq_eq
#print axioms TwoMirrors.gateStateBeq_eq
#print axioms TwoMirrors.overPathBeq_eq
#print axioms TwoMirrors.overPathListBeq_eq
#print axioms TwoMirrors.censusStateBeq_eq
#print axioms TwoMirrors.flipIfOddB_zero
#print axioms TwoMirrors.flipIfOddB_succ
#print axioms TwoMirrors.flipIfOddB_not
#print axioms TwoMirrors.flipIfOddB_add
#print axioms TwoMirrors.flipIfOddB_even
#print axioms TwoMirrors.flipIfOddB_odd
#print axioms TwoMirrors.stepSide_involutive
#print axioms TwoMirrors.altWalk_add
#print axioms TwoMirrors.altWalk_succ_right
#print axioms TwoMirrors.altWalk_rev_sub
#print axioms TwoMirrors.altWalk_bounce
#print axioms TwoMirrors.altWalk_even_true
#print axioms TwoMirrors.altWalk_even_false
#print axioms TwoMirrors.compPerm_pow_apply
#print axioms TwoMirrors.compPerm_inv_pow_apply
#print axioms TwoMirrors.tau0_conj_compPerm_zpow
#print axioms TwoMirrors.altWalk_zpow_or_tau0
#print axioms TwoMirrors.blockValid_mono
#print axioms TwoMirrors.frontValid_mono
#print axioms TwoMirrors.frontValid_append
#print axioms TwoMirrors.initBlock_valid
#print axioms TwoMirrors.popSide_valid
#print axioms TwoMirrors.foldBlocks_valid
#print axioms TwoMirrors.equal_step_path
#print axioms TwoMirrors.equal_step_loop
#print axioms TwoMirrors.altWalk_odd_fix
#print axioms TwoMirrors.gateStep_preserves
#print axioms TwoMirrors.runGateSteps_preserves
#print axioms TwoMirrors.checkGateChain_sound
#print axioms TwoMirrors.inComp_refl
#print axioms TwoMirrors.inComp_symm
#print axioms TwoMirrors.inComp_trans
#print axioms TwoMirrors.inComp_altWalk
#print axioms TwoMirrors.exists_altWalk_of_inComp
#print axioms TwoMirrors.eq_of_isCycleMax_of_zpow
#print axioms TwoMirrors.altWalk_gt_N_of_separated
#print axioms TwoMirrors.component_lt_done_of_separated
#print axioms TwoMirrors.censusStep_preserves
#print axioms TwoMirrors.runCensusSteps_preserves
#print axioms TwoMirrors.checkCensusChain_sound
#print axioms TwoMirrors.censusInit_inv
#print axioms TwoMirrors.census_covers_all_le

-- TwoMirrors/MaxLeanLeakEngine.lean (2 declarations)
#print axioms TwoMirrors.checkLeak_100k_ok
#print axioms TwoMirrors.checkLeak_2M_ok

-- TwoMirrors/MaxLeanLeak.lean (15 declarations)
#print axioms TwoMirrors.leak_zero
#print axioms TwoMirrors.leak_pos_of_fInv_lt
#print axioms TwoMirrors.leak_succ_nat
#print axioms TwoMirrors.block_signs_const
#print axioms TwoMirrors.leak_const_of_slope_zero
#print axioms TwoMirrors.leak_inc_of_slope_pos
#print axioms TwoMirrors.leak_dec_of_slope_neg
#print axioms TwoMirrors.evalLeakLeaf_valid
#print axioms TwoMirrors.mergeLeak_valid
#print axioms TwoMirrors.evalLeakTree_valid
#print axioms TwoMirrors.checkLeak_sound
#print axioms TwoMirrors.leak_profile_100000
#print axioms TwoMirrors.leak1List100k_eq_pellG
#print axioms TwoMirrors.leak_profile_2000000
#print axioms TwoMirrors.leak1List2M_eq_pellG

-- TwoMirrors/MaxLeanGatesCert.lean (53 declarations)
#print axioms TwoMirrors.gate1R_ok0
#print axioms TwoMirrors.gate1L_ok0
#print axioms TwoMirrors.gate2R_ok0
#print axioms TwoMirrors.gate2L_ok0
#print axioms TwoMirrors.gate3R_ok0
#print axioms TwoMirrors.gate3L_ok0
#print axioms TwoMirrors.gate4R_ok0
#print axioms TwoMirrors.gate4L_ok0
#print axioms TwoMirrors.gate5R_ok0
#print axioms TwoMirrors.gate5L_ok0
#print axioms TwoMirrors.gate6R_ok0
#print axioms TwoMirrors.gate6L_ok0
#print axioms TwoMirrors.gate7R_ok0
#print axioms TwoMirrors.gate7L_ok0
#print axioms TwoMirrors.gate8R_ok0
#print axioms TwoMirrors.gate8R_ok1
#print axioms TwoMirrors.gate8L_ok0
#print axioms TwoMirrors.gate9R_ok0
#print axioms TwoMirrors.gate9L_ok0
#print axioms TwoMirrors.gate9L_ok1
#print axioms TwoMirrors.gate10R_ok0
#print axioms TwoMirrors.gate10L_ok0
#print axioms TwoMirrors.gate11R_ok0
#print axioms TwoMirrors.gate11R_ok1
#print axioms TwoMirrors.gate11R_ok2
#print axioms TwoMirrors.gate11L_ok0
#print axioms TwoMirrors.gate12R_ok0
#print axioms TwoMirrors.gate12L_ok0
#print axioms TwoMirrors.gate12L_ok1
#print axioms TwoMirrors.gate13R_ok0
#print axioms TwoMirrors.gate13R_ok1
#print axioms TwoMirrors.gate13R_ok2
#print axioms TwoMirrors.gate13R_ok3
#print axioms TwoMirrors.gate13L_ok0
#print axioms TwoMirrors.gate13L_ok1
#print axioms TwoMirrors.gate13L_ok2
#print axioms TwoMirrors.gate13L_ok3
#print axioms TwoMirrors.gate14R_ok0
#print axioms TwoMirrors.gate14R_ok1
#print axioms TwoMirrors.gate14L_ok0
#print axioms TwoMirrors.gate14L_ok1
#print axioms TwoMirrors.gate15R_ok0
#print axioms TwoMirrors.gate15R_ok1
#print axioms TwoMirrors.gate15R_ok2
#print axioms TwoMirrors.gate15L_ok0
#print axioms TwoMirrors.gate15L_ok1
#print axioms TwoMirrors.gate25R_ok0
#print axioms TwoMirrors.gate25R_ok1
#print axioms TwoMirrors.gate25R_ok2
#print axioms TwoMirrors.gate25R_ok3
#print axioms TwoMirrors.gate25R_ok4
#print axioms TwoMirrors.gate25R_ok5
#print axioms TwoMirrors.gate25R_ok6

-- TwoMirrors/MaxLeanGates.lean (34 declarations)
#print axioms TwoMirrors.rightNegTau0_involutive
#print axioms TwoMirrors.rightNegTau1_involutive
#print axioms TwoMirrors.rightNeg_init_inv
#print axioms TwoMirrors.rightPosTau0_involutive
#print axioms TwoMirrors.rightPosTau1_involutive
#print axioms TwoMirrors.rightPos_init_inv
#print axioms TwoMirrors.leftNegTau0_involutive
#print axioms TwoMirrors.leftNegTau1_involutive
#print axioms TwoMirrors.leftNeg_init_inv_m1
#print axioms TwoMirrors.leftNeg_init_inv
#print axioms TwoMirrors.leftPosTau0_involutive
#print axioms TwoMirrors.leftPosTau1_involutive
#print axioms TwoMirrors.leftPos_init_inv
#print axioms TwoMirrors.pell_gate_orbit_neg
#print axioms TwoMirrors.pell_gate_orbit_pos
#print axioms TwoMirrors.isPeriodic_of_rightNeg_half
#print axioms TwoMirrors.gate_orbit_1
#print axioms TwoMirrors.gate_orbit_2
#print axioms TwoMirrors.gate_orbit_3
#print axioms TwoMirrors.gate_orbit_4
#print axioms TwoMirrors.gate_orbit_5
#print axioms TwoMirrors.gate_orbit_6
#print axioms TwoMirrors.gate_orbit_7
#print axioms TwoMirrors.gate_orbit_8
#print axioms TwoMirrors.gate_orbit_9
#print axioms TwoMirrors.gate_orbit_10
#print axioms TwoMirrors.gate_orbit_11
#print axioms TwoMirrors.gate_orbit_12
#print axioms TwoMirrors.gate_orbit_13
#print axioms TwoMirrors.gate_orbit_14
#print axioms TwoMirrors.gate_orbit_15
#print axioms TwoMirrors.all_periodic_lt_g15
#print axioms TwoMirrors.isPeriodic_pellG_24
#print axioms TwoMirrors.all_periodic_lt_g25

-- TwoMirrors/MaxLeanCensusCert.lean (57 declarations)
#print axioms TwoMirrors.censusAD_ok0
#print axioms TwoMirrors.censusAD_ok1
#print axioms TwoMirrors.censusAD_ok2
#print axioms TwoMirrors.censusAD_ok3
#print axioms TwoMirrors.censusAD_ok4
#print axioms TwoMirrors.censusAD_ok5
#print axioms TwoMirrors.censusAD_ok6
#print axioms TwoMirrors.censusAD_ok7
#print axioms TwoMirrors.censusAD_ok8
#print axioms TwoMirrors.censusAD_ok9
#print axioms TwoMirrors.censusAD_ok10
#print axioms TwoMirrors.censusAD_ok11
#print axioms TwoMirrors.censusAD_ok12
#print axioms TwoMirrors.censusAD_ok13
#print axioms TwoMirrors.censusAD_ok14
#print axioms TwoMirrors.censusAD_ok15
#print axioms TwoMirrors.censusAD_ok16
#print axioms TwoMirrors.censusAD_ok17
#print axioms TwoMirrors.censusAD_ok18
#print axioms TwoMirrors.censusAD_sep
#print axioms TwoMirrors.censusAB_ok0
#print axioms TwoMirrors.censusAB_ok1
#print axioms TwoMirrors.censusAB_ok2
#print axioms TwoMirrors.censusAB_ok3
#print axioms TwoMirrors.censusAB_ok4
#print axioms TwoMirrors.censusAB_ok5
#print axioms TwoMirrors.censusAB_ok6
#print axioms TwoMirrors.censusAB_ok7
#print axioms TwoMirrors.censusAB_ok8
#print axioms TwoMirrors.censusAB_ok9
#print axioms TwoMirrors.censusAB_ok10
#print axioms TwoMirrors.censusAB_ok11
#print axioms TwoMirrors.censusAB_ok12
#print axioms TwoMirrors.censusAB_ok13
#print axioms TwoMirrors.censusAB_ok14
#print axioms TwoMirrors.censusAB_ok15
#print axioms TwoMirrors.censusAB_ok16
#print axioms TwoMirrors.censusAB_ok17
#print axioms TwoMirrors.censusAB_ok18
#print axioms TwoMirrors.censusAB_ok19
#print axioms TwoMirrors.censusAB_ok20
#print axioms TwoMirrors.censusAB_ok21
#print axioms TwoMirrors.censusAB_ok22
#print axioms TwoMirrors.censusAB_ok23
#print axioms TwoMirrors.censusAB_sep
#print axioms TwoMirrors.adOver0_ok
#print axioms TwoMirrors.adCycle2Step0_ok
#print axioms TwoMirrors.adCycle2Half1_ok
#print axioms TwoMirrors.adCycle2Half2_ok
#print axioms TwoMirrors.adLongestStep0_ok
#print axioms TwoMirrors.adLongestSeg0_ok
#print axioms TwoMirrors.adLongestSeg1_ok
#print axioms TwoMirrors.adLongestSeg2_ok
#print axioms TwoMirrors.adLongestSeg3_ok
#print axioms TwoMirrors.abOver0_ok
#print axioms TwoMirrors.abOver1_ok
#print axioms TwoMirrors.abOver2_ok

-- TwoMirrors/MaxLeanCensus.lean (18 declarations)
#print axioms TwoMirrors.evalADOrbitTree_sound
#print axioms TwoMirrors.evalABOrbitTree_sound
#print axioms TwoMirrors.streamValid_mirrorA
#print axioms TwoMirrors.streamValid_mirrorD
#print axioms TwoMirrors.streamValid_mirrorB
#print axioms TwoMirrors.ad_over0_hits_le_100000
#print axioms TwoMirrors.cycle_of_2_full
#print axioms TwoMirrors.longest_cycle_100000
#print axioms TwoMirrors.ab_over0_gt_100000
#print axioms TwoMirrors.ab_over1_gt_100000
#print axioms TwoMirrors.ab_over2_gt_100000
#print axioms TwoMirrors.census_AD_100000
#print axioms TwoMirrors.census_AB_100000
#print axioms TwoMirrors.f_first_25
#print axioms TwoMirrors.cycle_of_0
#print axioms TwoMirrors.neighbour_AC_orbit_10
#print axioms TwoMirrors.sqTri_walls_first_5
#print axioms TwoMirrors.pell_four_cycles_first_6

-- TwoMirrors/MaxLean.lean (6 declarations)
#print axioms TwoMirrors.quadSquare_block_confined
#print axioms TwoMirrors.leak_profile_100000_pellG
#print axioms TwoMirrors.leak_profile_2000000_pellG
#print axioms TwoMirrors.gate_orbits_1_to_15
#print axioms TwoMirrors.prop_compute_checks_complete
#print axioms TwoMirrors.two_mirrors_max_lean_extensions

-- Bijection left/right inverse lemmas exposed for Palomar Challenge/Solution (6 declarations)
#print axioms TwoMirrors.fEquiv_left_inv
#print axioms TwoMirrors.fEquiv_right_inv
#print axioms TwoMirrors.fTriEquiv_left_inv
#print axioms TwoMirrors.fTriEquiv_right_inv
#print axioms TwoMirrors.compPerm_left_inv
#print axioms TwoMirrors.compPerm_right_inv
