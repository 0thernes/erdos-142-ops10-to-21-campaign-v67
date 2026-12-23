/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Machine-Checked Axiom Audit for Campaign v67 (OP-10..OP-21 Frontier Suite).
Every exported crown theorem across all 7 pillars + NonVacuity + AdversarialTests
must depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO custom axioms).
-/

import CampaignV66

-- Base Layer (`RatLog`, `FinSumCore`)
#print axioms CampaignV66.QRat.geom_tail_nat_bound
#print axioms CampaignV66.FinSumCore.nat_weighted_am_gm

-- Pillar 1 (`OP-10`, `OP-11`): All-Slope All-Order Generalized von Neumann & 4-AP → U³
#print axioms CampaignV66.GowersAllK.gvn_general_slopes_all_m
#print axioms CampaignV66.GowersAllK.gowers_1998_u3_gvn_4ap_zmod
#print axioms CampaignV66.GowersAllK.gowers_2001_all_k_gvn_zmod
#print axioms CampaignV66.GowersAllK.ap4_telescoping_identity
#print axioms CampaignV66.GowersAllK.ap4_deviation_controlled_by_u3

-- Pillar 2 (`OP-10`, `OP-12`, `OP-13`): Pure-ℤ[τ] 𝔽₅ⁿ Fourier & Gowers (1998) Prop 5.3 + 2dR Regularization + M03 Reduction
#print axioms CampaignV66.F5GoldenM03.parseval_f5_ztau
#print axioms CampaignV66.F5GoldenM03.fourth_moment_eq_u2_f5
#print axioms CampaignV66.F5GoldenM03.gowers_1998_prop53_u3_energy_f5
#print axioms CampaignV66.F5GoldenM03.odd_prime_quadratic_integration
#print axioms CampaignV66.F5GoldenM03.group_hom_kernel_card_lower_bound
#print axioms CampaignV66.F5GoldenM03.quadratic_rank_regularization_2dR_codim
#print axioms CampaignV66.F5GoldenM03.m03_quasipoly_r4_f5_reduction

-- Pillar 3 (`OP-12`, `OP-15`, `OP-15B`): Zero-Wrap P ≥ 2N-1, Two-Sided Bohr, UT₄(ℤ), Step-3 BCH, Leibman, Killer A/B
#print axioms CampaignV66.NilBohrUT4.exact_all_k_zero_wrap_equivalence
#print axioms CampaignV66.NilBohrUT4.zero_wrap_sharp_counterexample
#print axioms CampaignV66.NilBohrUT4.carry_cocycle_identity
#print axioms CampaignV66.NilBohrUT4.bracket_quadratic_third_deriv_vanishes
#print axioms CampaignV66.NilBohrUT4.bohr_interior_k_fold_containment
#print axioms CampaignV66.NilBohrUT4.bourgain_regular_bohr_existence
#print axioms CampaignV66.NilBohrUT4.bourgain_two_sided_regular_bohr_shell
#print axioms CampaignV66.NilBohrUT4.UT4.step3_nilpotent_g4_trivial
#print axioms CampaignV66.NilBohrUT4.UT4.step3_bch_exact_integer_identity
#print axioms CampaignV66.NilBohrUT4.UT4.ut4_degree1_leibman_vanishing
#print axioms CampaignV66.NilBohrUT4.killer_ab_multiplicative_vs_additive_separation

-- Pillar 4 (`OP-14`, `OP-14B`): Lovett (2019) Order-3 arank ≤ prank, Infinite Strict Separation, Cubic Polarization, Single-Atom M04
#print axioms CampaignV66.TensorRankM04.lovett_2019_arank_le_prank_order3
#print axioms CampaignV66.TensorRankM04.infinite_strict_arank_lt_prank_separation
#print axioms CampaignV66.TensorRankM04.cubic_polarization_exact
#print axioms CampaignV66.TensorRankM04.single_atom_conditioned_cubic_rank_no_cascade
#print axioms CampaignV66.TensorRankM04.m04_r5_f7_reduction

-- Pillar 5 (`OP-16`): Tier-7 Rankin (k=65..128), All-p dM² Behrend Lock, Sharp Dyadic Abel/Harmonic Erdős #3/#142 Threshold, θ₃ Collapse
#print axioms CampaignV66.Tier7Erdos142.apFree_mono
#print axioms CampaignV66.Tier7Erdos142.tier7_stage_logs_certified
#print axioms CampaignV66.Tier7Erdos142.tier7_all_64_lengths_k65_to_128_certified
#print axioms CampaignV66.Tier7Erdos142.all_p_separable_convex_curvature_lock
#print axioms CampaignV66.Tier7Erdos142.separable_convex_shell_ratio_lock
#print axioms CampaignV66.Tier7Erdos142.dyadic_abel_inv_sq_converges
#print axioms CampaignV66.Tier7Erdos142.harmonic_dyadic_diverges
#print axioms CampaignV66.Tier7Erdos142.harmonic_unbounded
#print axioms CampaignV66.Tier7Erdos142.kelley_meka_theta3_collapse

-- Pillar 6 (`OP-17`): Pure-Kernel Exact c₂(ℤ/7ℤ)=22, c₃(ℤ/4ℤ)≥41, c₃(ℤ/2ℤ)=6, All-Dim □ᵈ Box-Norm, Ajtai-Szemerédi, 4-Player NOF
#print axioms CampaignV66.CornersNOF.corners_z7_lower_bound_22
#print axioms CampaignV66.CornersNOF.corners_z7_upper_bound_22
#print axioms CampaignV66.CornersNOF.corners_z7_exact_22
#print axioms CampaignV66.CornersNOF.corners3_z4_lower_41
#print axioms CampaignV66.CornersNOF.corners3_z2_lower_6
#print axioms CampaignV66.CornersNOF.corners3_z2_upper_6
#print axioms CampaignV66.CornersNOF.all_dim_box_norm_ineq
#print axioms CampaignV66.CornersNOF.ajtai_szemeredi_d_corner_projection
#print axioms CampaignV66.CornersNOF.cfl_4player_nof_communication_bridge

-- Pillar 7 (`OP-18`, `OP-19`, `OP-21`): Pure-Integer Shannon MI & Submodularity, GGMT Fibring, ℤ-Freiman, Peluse PET U³, All-Order Gowers Dual, Phase Invariance, ut₄(ℤ) Jacobi
#print axioms CampaignV66.EntropyPeluseDuality.shannon_mutual_information_nonneg
#print axioms CampaignV66.EntropyPeluseDuality.shannon_submodularity_conditional_mi_nonneg
#print axioms CampaignV66.EntropyPeluseDuality.ggmt_sumset_entropy_fibring
#print axioms CampaignV66.EntropyPeluseDuality.freiman_z_doubling_chain
#print axioms CampaignV66.EntropyPeluseDuality.peluse_2019_annals_pet_u3_control_fp
#print axioms CampaignV66.EntropyPeluseDuality.gowers_self_dual_pairing
#print axioms CampaignV66.EntropyPeluseDuality.uSum_phase_invariant_all_order
#print axioms CampaignV66.EntropyPeluseDuality.uSum_linear_sign_gauge_invariant
#print axioms CampaignV66.EntropyPeluseDuality.ut4Lie_jacobi_identity

-- Non-Vacuity & Adversarial Negative Controls
#print axioms CampaignV66.NonVacuity.nonvacuity_m03_spec
#print axioms CampaignV66.NonVacuity.nonvacuity_m04_spec
#print axioms CampaignV66.NonVacuity.nonvacuity_peluse_f5
#print axioms CampaignV66.NonVacuity.nonvacuity_cfl_nof_z2
#print axioms CampaignV66.AdversarialTests.adversarial_z7_23_forces_corner
#print axioms CampaignV66.AdversarialTests.adversarial_ut4_strictly_step3_nonabelian
#print axioms CampaignV66.AdversarialTests.adversarial_shannon_mi_strictly_positive_correlated
#print axioms CampaignV66.AdversarialTests.adversarial_sepTensor_f5_not_rank1
