/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import SchurMixedUnitaryRank

/-!
# Verification Entrypoint

Runs `#check` and `#print axioms` on all 14 specification definitions, all 6
compared theorems, and all 62 supporting public lemmas (82 declarations total).
-/

#check @SchurMixedUnitaryRank.hadamard
#print axioms SchurMixedUnitaryRank.hadamard

#check @SchurMixedUnitaryRank.IsCorrelationMatrix
#print axioms SchurMixedUnitaryRank.IsCorrelationMatrix

#check @SchurMixedUnitaryRank.HasMixedUnitaryDecomp
#print axioms SchurMixedUnitaryRank.HasMixedUnitaryDecomp

#check @SchurMixedUnitaryRank.HasToroidalDecomp
#print axioms SchurMixedUnitaryRank.HasToroidalDecomp

#check @SchurMixedUnitaryRank.IsMixedUnitaryRank
#print axioms SchurMixedUnitaryRank.IsMixedUnitaryRank

#check @SchurMixedUnitaryRank.zeta
#print axioms SchurMixedUnitaryRank.zeta

#check @SchurMixedUnitaryRank.mubVec
#print axioms SchurMixedUnitaryRank.mubVec

#check @SchurMixedUnitaryRank.qFrame
#print axioms SchurMixedUnitaryRank.qFrame

#check @SchurMixedUnitaryRank.mubAtomVec
#print axioms SchurMixedUnitaryRank.mubAtomVec

#check @SchurMixedUnitaryRank.mubAtomMat
#print axioms SchurMixedUnitaryRank.mubAtomMat

#check @SchurMixedUnitaryRank.mubChannelMatrix
#print axioms SchurMixedUnitaryRank.mubChannelMatrix

#check @SchurMixedUnitaryRank.minMultiplicity
#print axioms SchurMixedUnitaryRank.minMultiplicity

#check @SchurMixedUnitaryRank.zv01WitnessWeights
#print axioms SchurMixedUnitaryRank.zv01WitnessWeights

#check @SchurMixedUnitaryRank.CyclicPRootFinite
#print axioms SchurMixedUnitaryRank.CyclicPRootFinite

#check @SchurMixedUnitaryRank.schur_mixed_unitary_iff_toroidal
#print axioms SchurMixedUnitaryRank.schur_mixed_unitary_iff_toroidal

#check @SchurMixedUnitaryRank.mub_atoms_unimodular
#print axioms SchurMixedUnitaryRank.mub_atoms_unimodular

#check @SchurMixedUnitaryRank.mub_span_finrank_eq
#print axioms SchurMixedUnitaryRank.mub_span_finrank_eq

#check @SchurMixedUnitaryRank.zv01_p3_simplex_mixed_unitary_rank
#print axioms SchurMixedUnitaryRank.zv01_p3_simplex_mixed_unitary_rank

#check @SchurMixedUnitaryRank.zv01_p3_explicit_rank_five
#print axioms SchurMixedUnitaryRank.zv01_p3_explicit_rank_five

#check @SchurMixedUnitaryRank.zv02_odd_prime_mixed_unitary_rank
#print axioms SchurMixedUnitaryRank.zv02_odd_prime_mixed_unitary_rank

#check @SchurMixedUnitaryRank.cyclicPRootFinite_three
#print axioms SchurMixedUnitaryRank.cyclicPRootFinite_three

#check @SchurMixedUnitaryRank.mubChannelMatrix_rank_eq
#print axioms SchurMixedUnitaryRank.mubChannelMatrix_rank_eq

#check @SchurMixedUnitaryRank.mubChannelMatrix_opSys_rank_eq
#print axioms SchurMixedUnitaryRank.mubChannelMatrix_opSys_rank_eq

#check @SchurMixedUnitaryRank.admissible_atoms_finite
#print axioms SchurMixedUnitaryRank.admissible_atoms_finite

-- Supporting public lemmas across SchurToroidal, MubFourier, and Main

#check @SchurMixedUnitaryRank.bjorckMap_injective_of_norm_one
#print axioms SchurMixedUnitaryRank.bjorckMap_injective_of_norm_one

#check @SchurMixedUnitaryRank.bjorckMap_is_cyclicPRoot
#print axioms SchurMixedUnitaryRank.bjorckMap_is_cyclicPRoot

#check @SchurMixedUnitaryRank.caratheodory_toroidal
#print axioms SchurMixedUnitaryRank.caratheodory_toroidal

#check @SchurMixedUnitaryRank.cyclic3_root_classification
#print axioms SchurMixedUnitaryRank.cyclic3_root_classification

#check @SchurMixedUnitaryRank.eq_one_or_zeta3_of_cube_eq_one
#print axioms SchurMixedUnitaryRank.eq_one_or_zeta3_of_cube_eq_one

#check @SchurMixedUnitaryRank.exists_rat_pos_sum_lt_avoid_hyperplanes
#print axioms SchurMixedUnitaryRank.exists_rat_pos_sum_lt_avoid_hyperplanes

#check @SchurMixedUnitaryRank.finrank_hermSubmodule
#print axioms SchurMixedUnitaryRank.finrank_hermSubmodule

#check @SchurMixedUnitaryRank.finrank_ker_diagDiffMap_le
#print axioms SchurMixedUnitaryRank.finrank_ker_diagDiffMap_le

#check @SchurMixedUnitaryRank.finrank_ker_frameSpanMapC
#print axioms SchurMixedUnitaryRank.finrank_ker_frameSpanMapC

#check @SchurMixedUnitaryRank.finrank_ker_frameSpanMapR
#print axioms SchurMixedUnitaryRank.finrank_ker_frameSpanMapR

#check @SchurMixedUnitaryRank.finrank_range_frameSpanMapC
#print axioms SchurMixedUnitaryRank.finrank_range_frameSpanMapC

#check @SchurMixedUnitaryRank.finrank_range_frameSpanMapR
#print axioms SchurMixedUnitaryRank.finrank_range_frameSpanMapR

#check @SchurMixedUnitaryRank.fourierMat_apply
#print axioms SchurMixedUnitaryRank.fourierMat_apply

#check @SchurMixedUnitaryRank.frameAtomMat_conjTranspose
#print axioms SchurMixedUnitaryRank.frameAtomMat_conjTranspose

#check @SchurMixedUnitaryRank.isCorrelationMatrix_of_toroidal
#print axioms SchurMixedUnitaryRank.isCorrelationMatrix_of_toroidal

#check @SchurMixedUnitaryRank.ker_diagEval_comp_frameSpanR
#print axioms SchurMixedUnitaryRank.ker_diagEval_comp_frameSpanR

#check @SchurMixedUnitaryRank.mem_ker_frameSpanMapC_iff
#print axioms SchurMixedUnitaryRank.mem_ker_frameSpanMapC_iff

#check @SchurMixedUnitaryRank.mubAtomMat_eq_qFrame_conj
#print axioms SchurMixedUnitaryRank.mubAtomMat_eq_qFrame_conj

#check @SchurMixedUnitaryRank.mubAtomVec_eq_qFrame_mulVec
#print axioms SchurMixedUnitaryRank.mubAtomVec_eq_qFrame_mulVec

#check @SchurMixedUnitaryRank.mubAtomVec_fst
#print axioms SchurMixedUnitaryRank.mubAtomVec_fst

#check @SchurMixedUnitaryRank.mubChannelMatrix_eq_qFrame_conj
#print axioms SchurMixedUnitaryRank.mubChannelMatrix_eq_qFrame_conj

#check @SchurMixedUnitaryRank.mubChannelMatrix_isCorrelation
#print axioms SchurMixedUnitaryRank.mubChannelMatrix_isCorrelation

#check @SchurMixedUnitaryRank.mubVec_norm
#print axioms SchurMixedUnitaryRank.mubVec_norm

#check @SchurMixedUnitaryRank.mubYChannel_conjTranspose
#print axioms SchurMixedUnitaryRank.mubYChannel_conjTranspose

#check @SchurMixedUnitaryRank.mubYChannel_mulVec_injective
#print axioms SchurMixedUnitaryRank.mubYChannel_mulVec_injective

#check @SchurMixedUnitaryRank.mubYMat_conjTranspose
#print axioms SchurMixedUnitaryRank.mubYMat_conjTranspose

#check @SchurMixedUnitaryRank.mubY_span_finrank_eq
#print axioms SchurMixedUnitaryRank.mubY_span_finrank_eq

#check @SchurMixedUnitaryRank.mul_star_eq_one_of_norm_eq_one
#print axioms SchurMixedUnitaryRank.mul_star_eq_one_of_norm_eq_one

#check @SchurMixedUnitaryRank.mul_star_re
#print axioms SchurMixedUnitaryRank.mul_star_re

#check @SchurMixedUnitaryRank.mul_star_self_eq_normSq
#print axioms SchurMixedUnitaryRank.mul_star_self_eq_normSq

#check @SchurMixedUnitaryRank.norm_eq_one_of_mul_star_eq_one
#print axioms SchurMixedUnitaryRank.norm_eq_one_of_mul_star_eq_one

#check @SchurMixedUnitaryRank.p3_admissible_atom_eq_mubAtomMat
#print axioms SchurMixedUnitaryRank.p3_admissible_atom_eq_mubAtomMat

#check @SchurMixedUnitaryRank.qFrameConjLin_injective
#print axioms SchurMixedUnitaryRank.qFrameConjLin_injective

#check @SchurMixedUnitaryRank.qFrame_conj_topLeft
#print axioms SchurMixedUnitaryRank.qFrame_conj_topLeft

#check @SchurMixedUnitaryRank.qFrame_conj_vecMulVec
#print axioms SchurMixedUnitaryRank.qFrame_conj_vecMulVec

#check @SchurMixedUnitaryRank.qFrame_topLeft
#print axioms SchurMixedUnitaryRank.qFrame_topLeft

#check @SchurMixedUnitaryRank.real_smul_matrix_eq_complex_smul
#print axioms SchurMixedUnitaryRank.real_smul_matrix_eq_complex_smul

#check @SchurMixedUnitaryRank.star_mul_eq_one_of_norm_eq_one
#print axioms SchurMixedUnitaryRank.star_mul_eq_one_of_norm_eq_one

#check @SchurMixedUnitaryRank.star_mul_self_eq_normSq
#print axioms SchurMixedUnitaryRank.star_mul_self_eq_normSq

#check @SchurMixedUnitaryRank.star_zeta
#print axioms SchurMixedUnitaryRank.star_zeta

#check @SchurMixedUnitaryRank.star_zeta_pow
#print axioms SchurMixedUnitaryRank.star_zeta_pow

#check @SchurMixedUnitaryRank.star_zeta_zpow
#print axioms SchurMixedUnitaryRank.star_zeta_zpow

#check @SchurMixedUnitaryRank.sum_mubVec_outer_eq_p_one
#print axioms SchurMixedUnitaryRank.sum_mubVec_outer_eq_p_one

#check @SchurMixedUnitaryRank.sum_zeta_zpow
#print axioms SchurMixedUnitaryRank.sum_zeta_zpow

#check @SchurMixedUnitaryRank.sum_zeta_zpow_sub_fin
#print axioms SchurMixedUnitaryRank.sum_zeta_zpow_sub_fin

#check @SchurMixedUnitaryRank.toroidal_atom_in_range_qFrame
#print axioms SchurMixedUnitaryRank.toroidal_atom_in_range_qFrame

#check @SchurMixedUnitaryRank.unimodular_range_atom_mem_mub_span
#print axioms SchurMixedUnitaryRank.unimodular_range_atom_mem_mub_span

#check @SchurMixedUnitaryRank.zeta3_pow_three
#print axioms SchurMixedUnitaryRank.zeta3_pow_three

#check @SchurMixedUnitaryRank.zeta3_sum_zero
#print axioms SchurMixedUnitaryRank.zeta3_sum_zero

#check @SchurMixedUnitaryRank.zeta_eq_exp_ofReal_mul_I
#print axioms SchurMixedUnitaryRank.zeta_eq_exp_ofReal_mul_I

#check @SchurMixedUnitaryRank.zeta_ne_zero
#print axioms SchurMixedUnitaryRank.zeta_ne_zero

#check @SchurMixedUnitaryRank.zeta_norm
#print axioms SchurMixedUnitaryRank.zeta_norm

#check @SchurMixedUnitaryRank.zeta_pow_eq_exp
#print axioms SchurMixedUnitaryRank.zeta_pow_eq_exp

#check @SchurMixedUnitaryRank.zeta_pow_p
#print axioms SchurMixedUnitaryRank.zeta_pow_p

#check @SchurMixedUnitaryRank.zeta_zpow_eq_exp
#print axioms SchurMixedUnitaryRank.zeta_zpow_eq_exp

#check @SchurMixedUnitaryRank.zeta_zpow_eq_of_dvd
#print axioms SchurMixedUnitaryRank.zeta_zpow_eq_of_dvd

#check @SchurMixedUnitaryRank.zeta_zpow_eq_one_iff
#print axioms SchurMixedUnitaryRank.zeta_zpow_eq_one_iff

#check @SchurMixedUnitaryRank.zeta_zpow_p
#print axioms SchurMixedUnitaryRank.zeta_zpow_p
