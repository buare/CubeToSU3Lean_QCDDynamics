import CubeToSU3

/-!
# Headline audit

Run from the project root after `lake build`:

    lake env lean CheckAll.lean

Each line prints the axioms a headline theorem depends on.  Expected:
mathematical theorems depend on at most `propext`, `Classical.choice`,
`Quot.sound` (the integer CG layer on at most `propext`, `Quot.sound`);
only `physical_ledger` depends on declared physical inputs, namely the eight
`axiom`s of `PhysicsInputs`.  The three dictionary `axiom`s of `AnomalyLedger`
(eleven declared inputs in total) must not appear in any line.
No line should mention `sorryAx`.
-/

-- 主幹:群代數 → su(3) → SU(3)
#print axioms CubeToSU3.D_is_cross
#print axioms CubeToSU3.Continuous.expSU3_surjective
#print axioms CubeToSU3.Continuous.expSU3_surjective_of_unitarySpectralTheorem3

-- 連結變數 = exp(θD)
#print axioms CubeToSU3.Lattice.PmatM_add_PmatM
#print axioms CubeToSU3.Lattice.DmatM_conj
#print axioms CubeToSU3.Lattice.exp_theta_DmatM

-- 根與權
#print axioms CubeToSU3.Root.rootOf_injective_off_axis

-- 動力學與校準
#print axioms CubeToSU3.QCD.fieldStrengthG_sub_naive
#print axioms CubeToSU3.Calibration.gS_MZ_central_sq_gt_one
#print axioms CubeToSU3.Calibration.recover_naiveRHS

-- CG 層
#print axioms CubeToSU3.CG.completeness
#print axioms CubeToSU3.CG.meson_completeness
#print axioms CubeToSU3.CG.completeness3
#print axioms CubeToSU3.CG.bcj
#print axioms CubeToSU3.CG.colour_structures_two
#print axioms CubeToSU3.CG.commutes_iff_circulant
#print axioms CubeToSU3.CG.broken_mode_split
#print axioms CubeToSU3.CG.Hb_sym_sector
#print axioms CubeToSU3.CG.gluon_completeness
#print axioms CubeToSU3.CG.mass_decomposition
#print axioms CubeToSU3.CG.isospin_survives

-- 手性不由有限核心決定;物理輸入帳本
#print axioms CubeToSU3.cube_index_zero
#print axioms CubeToSU3.PhysicsInputs.physical_ledger

-- Δ_nonlinear:膠子自作用的色結構
#print axioms CubeToSU3.CG.f3_identity_decouples
#print axioms CubeToSU3.CG.quartic_is_glued
#print axioms CubeToSU3.CG.glued_bcj

-- Δ_spacetime^cube:格點拉普拉斯
#print axioms CubeToSU3.CG.Lattice3.laplacian_eigen
#print axioms CubeToSU3.CG.Lattice3.spectrum_multiplicities
-- 色因子與 b₀
#print axioms CubeToSU3.CG.fundamental_casimir
#print axioms CubeToSU3.CG.adjoint_casimir
#print axioms CubeToSU3.CG.b0_positive_iff

-- WeightFlow / RGBridge (added): every theorem in both files
#print axioms CubeToSU3.WeightFlow.D_eq_P_sub_P2
#print axioms CubeToSU3.WeightFlow.P_cube
#print axioms CubeToSU3.WeightFlow.D_root_expansion
#print axioms CubeToSU3.WeightFlow.D_eq_cross
#print axioms CubeToSU3.WeightFlow.D_kills_n
#print axioms CubeToSU3.WeightFlow.D_e0
#print axioms CubeToSU3.WeightFlow.D_e1
#print axioms CubeToSU3.WeightFlow.D_e2
#print axioms CubeToSU3.WeightFlow.plane_P_from_D
#print axioms CubeToSU3.WeightFlow.P_comm_D
#print axioms CubeToSU3.WeightFlow.swap_anticomm_D
#print axioms CubeToSU3.WeightFlow.swap_not_comm_D
#print axioms CubeToSU3.WeightFlow.R_sq_eq_P
#print axioms CubeToSU3.WeightFlow.R_cube_neg
#print axioms CubeToSU3.WeightFlow.R_comm_D
#print axioms CubeToSU3.WeightFlow.w_zero_sum
#print axioms CubeToSU3.WeightFlow.w_axis
#print axioms CubeToSU3.WeightFlow.comp_weight
#print axioms CubeToSU3.WeightFlow.w_one_yang
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_zhen
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_kan
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_gen
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_xun
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_li
#print axioms CubeToSU3.WeightFlow.D_weight_is_root_dui
#print axioms CubeToSU3.WeightFlow.D_norm_ratio
#print axioms CubeToSU3.WeightFlow.petrie_is_R
#print axioms CubeToSU3.WeightFlow.petrie_one_line
#print axioms CubeToSU3.WeightFlow.petrie_alternates
#print axioms CubeToSU3.WeightFlow.petrie_two_is_P
#print axioms CubeToSU3.WeightFlow.petrie_three_is_comp
#print axioms CubeToSU3.WeightFlow.petrie_period_six
#print axioms CubeToSU3.RGBridge.basis_length
#print axioms CubeToSU3.RGBridge.coords_basis
#print axioms CubeToSU3.RGBridge.killing_eq_six_trace
#print axioms CubeToSU3.RGBridge.CA_over_TF_eq
#print axioms CubeToSU3.RGBridge.trace_gram
#print axioms CubeToSU3.RGBridge.casimir_fund
#print axioms CubeToSU3.RGBridge.CF_over_TF_times3_eq
#print axioms CubeToSU3.RGBridge.CA_over_CF
#print axioms CubeToSU3.RGBridge.casimir_trace_consistency
#print axioms CubeToSU3.RGBridge.CA_eq
#print axioms CubeToSU3.RGBridge.CA_over_TF_even
#print axioms CubeToSU3.RGBridge.beta0Times3_formula
#print axioms CubeToSU3.RGBridge.beta0_table
#print axioms CubeToSU3.RGBridge.asymptotic_freedom_iff
#print axioms CubeToSU3.RGBridge.beta0_distinguishes_N
#print axioms CubeToSU3.RGBridge.N_sq_zero
#print axioms CubeToSU3.RGBridge.shear_eq_exp
#print axioms CubeToSU3.RGBridge.shear_add
#print axioms CubeToSU3.RGBridge.shear_zero
#print axioms CubeToSU3.RGBridge.shear_inverse
#print axioms CubeToSU3.RGBridge.shear_inverse_linear
#print axioms CubeToSU3.RGBridge.shear_arithmetic
#print axioms CubeToSU3.RGBridge.landau_pole
#print axioms CubeToSU3.RGBridge.no_running_iff

-- DaguaCube / CubeS4 (added): every theorem in both files; Lean core only
-- DaguaCube: 64 theorems
#print axioms CubeToSU3.Dagua.pub_complete
#print axioms CubeToSU3.Dagua.pub_matches
#print axioms CubeToSU3.Dagua.T_involution
#print axioms CubeToSU3.Dagua.fiber_param
#print axioms CubeToSU3.Dagua.diag_invariant
#print axioms CubeToSU3.Dagua.pure_is_yun1
#print axioms CubeToSU3.Dagua.N_closed
#print axioms CubeToSU3.Dagua.he_shi
#print axioms CubeToSU3.Dagua.he_shengcheng
#print axioms CubeToSU3.Dagua.he_wu
#print axioms CubeToSU3.Dagua.he_klein
#print axioms CubeToSU3.Dagua.yuan_parity
#print axioms CubeToSU3.Dagua.yuan_parity_hex
#print axioms CubeToSU3.Dagua.N_not_symmetric
#print axioms CubeToSU3.Dagua.shells
#print axioms CubeToSU3.Dagua.parents
#print axioms CubeToSU3.Dagua.one_flip_adjacent
#print axioms CubeToSU3.Dagua.same_yun_even
#print axioms CubeToSU3.Dagua.box_axes
#print axioms CubeToSU3.Dagua.octant_is_upper
#print axioms CubeToSU3.Dagua.lambda2_distinct
#print axioms CubeToSU3.Dagua.lambda1_27
#print axioms CubeToSU3.Dagua.yun9_center
#print axioms CubeToSU3.Dagua.circ_ends
#print axioms CubeToSU3.Dagua.circ_opposite
#print axioms CubeToSU3.Dagua.circ_sectors
#print axioms CubeToSU3.Dagua.circ_each_once
#print axioms CubeToSU3.Dagua.circ_steps
#print axioms CubeToSU3.Dagua.parity_is_w1
#print axioms CubeToSU3.Dagua.yuan_charge_sign
#print axioms CubeToSU3.Dagua.mass_pair_crosses
#print axioms CubeToSU3.Dagua.outer_flip_charge
#print axioms CubeToSU3.Dagua.inner_flip_charge
#print axioms CubeToSU3.Dagua.transversal
#print axioms CubeToSU3.Dagua.mv_linear
#print axioms CubeToSU3.Dagua.K_meets_diag_trivially
#print axioms CubeToSU3.Dagua.elem_mem
#print axioms CubeToSU3.Dagua.upper_lower_in_family
#print axioms CubeToSU3.Dagua.elem_recover
#print axioms CubeToSU3.Dagua.decode_mv
#print axioms CubeToSU3.Dagua.mv_injective
#print axioms CubeToSU3.Dagua.K_injective
#print axioms CubeToSU3.Dagua.elem_comb
#print axioms CubeToSU3.Dagua.xo_self
#print axioms CubeToSU3.Dagua.xo_zero_eq
#print axioms CubeToSU3.Dagua.diff_of_span
#print axioms CubeToSU3.Dagua.swap_mid
#print axioms CubeToSU3.Dagua.eq_of_diff
#print axioms CubeToSU3.Dagua.IsCompl.zero
#print axioms CubeToSU3.Dagua.IsCompl.sel
#print axioms CubeToSU3.Dagua.IsCompl.pxo
#print axioms CubeToSU3.Dagua.compl_is_K
#print axioms CubeToSU3.Dagua.memK_iff
#print axioms CubeToSU3.Dagua.xo_four
#print axioms CubeToSU3.Dagua.span_aux
#print axioms CubeToSU3.Dagua.mv_zero
#print axioms CubeToSU3.Dagua.xo_back
#print axioms CubeToSU3.Dagua.K_is_compl
#print axioms CubeToSU3.Dagua.compl_exactly_512
#print axioms CubeToSU3.Dagua.xor_involution
#print axioms CubeToSU3.Dagua.xor_conj_trivial
#print axioms CubeToSU3.Dagua.xor_layers
#print axioms CubeToSU3.Dagua.conj_by_swap
#print axioms CubeToSU3.Dagua.zong_not_xor
-- CubeS4: 15 theorems
#print axioms CubeToSU3.CubeS4.P_def
#print axioms CubeToSU3.CubeS4.X_def
#print axioms CubeToSU3.CubeS4.T_def
#print axioms CubeToSU3.CubeS4.GA_words
#print axioms CubeToSU3.CubeS4.G24_words
#print axioms CubeToSU3.CubeS4.GA_closed
#print axioms CubeToSU3.CubeS4.G24_closed
#print axioms CubeToSU3.CubeS4.GA_sub
#print axioms CubeToSU3.CubeS4.order_dist
#print axioms CubeToSU3.CubeS4.respects_cuo
#print axioms CubeToSU3.CubeS4.act_hom
#print axioms CubeToSU3.CubeS4.act_injective
#print axioms CubeToSU3.CubeS4.act_onto_S4
#print axioms CubeToSU3.CubeS4.act_onto_A4
#print axioms CubeToSU3.CubeS4.iso_summary

-- WeylS4 (added): the 24-element image of WeylReal, the CubeS4 group ⟨P, X, T⟩
-- and S₄ are one group
#print axioms CubeToSU3.WeylS4.vAct_mul
#print axioms CubeToSU3.WeylS4.vAct_trivial_iff
#print axioms CubeToSU3.WeylS4.vtxList_mul
#print axioms CubeToSU3.WeylS4.vtxList_injective
#print axioms CubeToSU3.WeylS4.dAct_mul
#print axioms CubeToSU3.WeylS4.cubeDiag
#print axioms CubeToSU3.WeylS4.act_vtxList
#print axioms CubeToSU3.WeylS4.dAct_trivial_iff
#print axioms CubeToSU3.WeylS4.cubeDiag_eq_one_iff
#print axioms CubeToSU3.WeylS4.cubeDiag_surjective
#print axioms CubeToSU3.WeylS4.cubeSym_quot_mulEquiv_S4
#print axioms CubeToSU3.WeylS4.weylAction_eq_one_iff
#print axioms CubeToSU3.WeylS4.ker_cubeDiag_eq_ker_weylAction
#print axioms CubeToSU3.WeylS4.centralNeg_not_mem
#print axioms CubeToSU3.WeylS4.vtxList_cP
#print axioms CubeToSU3.WeylS4.vtxList_cX
#print axioms CubeToSU3.WeylS4.vtxList_cT
#print axioms CubeToSU3.WeylS4.mem_cubePXT_iff_mem_G24
#print axioms CubeToSU3.WeylS4.vtxList_wordC
#print axioms CubeToSU3.WeylS4.G24_has_words
#print axioms CubeToSU3.WeylS4.closure_PXT_eq_cubePXT
#print axioms CubeToSU3.WeylS4.restrict_bijective
#print axioms CubeToSU3.WeylS4.cubePXT_mulEquiv_weylImage
#print axioms CubeToSU3.WeylS4.cubePXT_mulEquiv_S4
#print axioms CubeToSU3.WeylS4.weylImage_mulEquiv_S4
#print axioms CubeToSU3.WeylS4.cubePXT_mulEquiv_S4_apply
#print axioms CubeToSU3.WeylS4.weylImage_card
#print axioms CubeToSU3.WeylS4.cubePXT_card
#print axioms CubeToSU3.WeylS4.weyl_cube_S4_summary

-- AnomalyLedger (added): every theorem; the three dictionary axioms must not appear
#print axioms CubeToSU3.Anomaly.xQ_spectrum_unique
#print axioms CubeToSU3.Anomaly.family_split_unique
#print axioms CubeToSU3.Anomaly.anomalies_all_vanish
#print axioms CubeToSU3.Anomaly.colour_vector_like
#print axioms CubeToSU3.Anomaly.xCubed_by_family

-- CubeInD (added): D is the cross product with the cube vertex 坤; Lean core only
#print axioms CubeToSU3.CubeInD.P_sq_eq_transpose
#print axioms CubeToSU3.CubeInD.D_eq_P_sub_transpose
#print axioms CubeToSU3.CubeInD.crossMat_mulVec
#print axioms CubeToSU3.CubeInD.D_eq_crossMat_kun
#print axioms CubeToSU3.CubeInD.D_eq_neg_crossMat_qian
#print axioms CubeToSU3.CubeInD.D_mulVec_eq_cross_kun
#print axioms CubeToSU3.CubeInD.D_mulVec_eq_cross_qian
#print axioms CubeToSU3.CubeInD.D_kills_qian_kun
#print axioms CubeToSU3.CubeInD.D_vtx_eq_zero_iff
#print axioms CubeToSU3.CubeInD.D_vtx_eq_two_rootOf
#print axioms CubeToSU3.CubeInD.D_vtx_table
#print axioms CubeToSU3.CubeInD.D_vtx_norm_sq
#print axioms CubeToSU3.CubeInD.cube_in_D

-- CubeInDSpectrum (added): H = i·D is Hermitian, energies 0 (乾-坤 axis) and ∓√3 (Fourier modes)
#print axioms CubeToSU3.CubeInD.toMatC_D
#print axioms CubeToSU3.CubeInD.Dc_eq_neg_DmatM
#print axioms CubeToSU3.CubeInD.Dc_conjTranspose
#print axioms CubeToSU3.CubeInD.H_isHermitian
#print axioms CubeToSU3.CubeInD.H_mulVec_axis
#print axioms CubeToSU3.CubeInD.D_mulVec_cube_root
#print axioms CubeToSU3.CubeInD.D_mulVec_cube_root_conj
#print axioms CubeToSU3.CubeInD.omega3_cube
#print axioms CubeToSU3.CubeInD.omega3_sub_sq
#print axioms CubeToSU3.CubeInD.H_mulVec_fourier
#print axioms CubeToSU3.CubeInD.H_mulVec_fourier_conj
#print axioms CubeToSU3.CubeInD.H_spectrum

-- HermitianCommutant (added): Hermitian and commuting with P  ⇔  a·1 + b·P + b̄·P², (a, b) ∈ ℝ × ℂ unique; i·D is a = 0, b = i
#print axioms CubeToSU3.CubeInD.toMatC_P
#print axioms CubeToSU3.CubeInD.Pc_sq
#print axioms CubeToSU3.CubeInD.Dc_eq_Pc_sub_sq
#print axioms CubeToSU3.CubeInD.circC_eq_poly
#print axioms CubeToSU3.CubeInD.circC_eq_circulant
#print axioms CubeToSU3.CubeInD.circC_commute
#print axioms CubeToSU3.CubeInD.commute_Pc_iff
#print axioms CubeToSU3.CubeInD.circC_isHermitian_iff
#print axioms CubeToSU3.CubeInD.hermCirc_eq_circC
#print axioms CubeToSU3.CubeInD.hermitian_commute_Pc_iff
#print axioms CubeToSU3.CubeInD.hermCirc_injective
#print axioms CubeToSU3.CubeInD.hermitian_commute_Pc_iff_existsUnique
#print axioms CubeToSU3.CubeInD.H_eq_hermCirc
#print axioms CubeToSU3.CubeInD.circC_mulVec_cube_root
#print axioms CubeToSU3.CubeInD.hermCirc_mulVec_cube_root

-- CubeQubits (added): the cube's adjacency matrix is X₁ + X₂ + X₃ on three qubits; Lean core only
#print axioms CubeToSU3.Qubits.A_eq_three_qubit_X
#print axioms CubeToSU3.Qubits.A_eq_one_iff_flip
#print axioms CubeToSU3.Qubits.X_flips
#print axioms CubeToSU3.Qubits.A_walsh_eigen
#print axioms CubeToSU3.Qubits.walsh_orthogonal
#print axioms CubeToSU3.Qubits.walsh_norm_sq
#print axioms CubeToSU3.Qubits.energy_multiplicities
#print axioms CubeToSU3.Qubits.extreme_states
#print axioms CubeToSU3.Qubits.cube_three_qubits

-- CubeGeneratesSu3 (added): the cube conjugates of D and i(J − 1) generate su(3); exp reaches all of SU(3)
#print axioms CubeToSU3.Continuous.cubeLieClosure_eq_su3
#print axioms CubeToSU3.Continuous.cubeLieClosure_eq_su3LieSubalgebra
#print axioms CubeToSU3.Continuous.cube_generates_SU3
#print axioms CubeToSU3.Continuous.exp_theta_Dc
#print axioms CubeToSU3.Continuous.exp_neg_theta_Dc

-- WilsonAction normalization (added): corner sum = 4 × per-face sum under ReverseInv
#print axioms CubeToSU3.Lattice.gaugeAct_reverseInv
#print axioms CubeToSU3.Lattice.wilsonAction_eq_four_mul_faces
#print axioms CubeToSU3.Lattice.cubeConn_wilsonActionFaces
#print axioms CubeToSU3.Lattice.cubeConn_not_reverseInv
#print axioms CubeToSU3.Lattice.orientedConn_wilsonActionFaces
#print axioms CubeToSU3.Lattice.orientedConn_wilsonAction

-- FlavourA4 (added): 3 ⊗ 3 = 1 + 1′ + 1″ + 3 + 3 for the cube's A₄, allowed mass terms, XT-invariance gives the TM1 column (2/3, 1/6, 1/6)
#print axioms CubeToSU3.FlavourA4.Pm_mulVec
#print axioms CubeToSU3.FlavourA4.Xm_mulVec
#print axioms CubeToSU3.FlavourA4.Tm_mulVec
#print axioms CubeToSU3.FlavourA4.XTm_mulVec
#print axioms CubeToSU3.FlavourA4.Xm_mul_Tm
#print axioms CubeToSU3.FlavourA4.sgn_P_aux
#print axioms CubeToSU3.FlavourA4.sgn_X_aux
#print axioms CubeToSU3.FlavourA4.sgn_T_aux
#print axioms CubeToSU3.FlavourA4.P_eq_cube
#print axioms CubeToSU3.FlavourA4.X_eq_cube
#print axioms CubeToSU3.FlavourA4.T_eq_cube
#print axioms CubeToSU3.FlavourA4.ap_comp_XT
#print axioms CubeToSU3.FlavourA4.XT_eq_cube
#print axioms CubeToSU3.FlavourA4.sing_P
#print axioms CubeToSU3.FlavourA4.sing_X
#print axioms CubeToSU3.FlavourA4.sing'_P
#print axioms CubeToSU3.FlavourA4.sing'_X
#print axioms CubeToSU3.FlavourA4.sing''_P
#print axioms CubeToSU3.FlavourA4.sing''_X
#print axioms CubeToSU3.FlavourA4.tripS_P
#print axioms CubeToSU3.FlavourA4.tripS_X
#print axioms CubeToSU3.FlavourA4.tripA_P
#print axioms CubeToSU3.FlavourA4.tripA_X
#print axioms CubeToSU3.FlavourA4.singlets_reconstruct
#print axioms CubeToSU3.FlavourA4.triplets_reconstruct
#print axioms CubeToSU3.FlavourA4.tensor_decomposition
#print axioms CubeToSU3.FlavourA4.om_rel
#print axioms CubeToSU3.FlavourA4.Pm_transpose
#print axioms CubeToSU3.FlavourA4.Xm_transpose
#print axioms CubeToSU3.FlavourA4.PtCP
#print axioms CubeToSU3.FlavourA4.XtCX
#print axioms CubeToSU3.FlavourA4.singletForm_iff
#print axioms CubeToSU3.FlavourA4.invariant_form_iff
#print axioms CubeToSU3.FlavourA4.sing_eq_form
#print axioms CubeToSU3.FlavourA4.sing'_eq_form
#print axioms CubeToSU3.FlavourA4.sing''_eq_form
#print axioms CubeToSU3.FlavourA4.tripletMap_iff
#print axioms CubeToSU3.FlavourA4.tripS_tc
#print axioms CubeToSU3.FlavourA4.tripA_tc
#print axioms CubeToSU3.FlavourA4.tc_span
#print axioms CubeToSU3.FlavourA4.Pm_mul
#print axioms CubeToSU3.FlavourA4.mul_Pm
#print axioms CubeToSU3.FlavourA4.Xm_mul
#print axioms CubeToSU3.FlavourA4.mul_Xm
#print axioms CubeToSU3.FlavourA4.commutant_PX
#print axioms CubeToSU3.FlavourA4.XTm_transpose
#print axioms CubeToSU3.FlavourA4.XTm_mul_self
#print axioms CubeToSU3.FlavourA4.XTm_mul
#print axioms CubeToSU3.FlavourA4.mul_XTm
#print axioms CubeToSU3.FlavourA4.XT_invariant_iff_commute
#print axioms CubeToSU3.FlavourA4.XT_commute_eigen
#print axioms CubeToSU3.FlavourA4.XT_invariant_eigen
#print axioms CubeToSU3.FlavourA4.det_XTm
#print axioms CubeToSU3.FlavourA4.XT_odd_iff
#print axioms CubeToSU3.FlavourA4.Vmat_conjTranspose_eq
#print axioms CubeToSU3.FlavourA4.Vmat_conjTranspose_011
#print axioms CubeToSU3.FlavourA4.Uω_conjTranspose
#print axioms CubeToSU3.FlavourA4.Uω_conjTranspose_011
#print axioms CubeToSU3.FlavourA4.tm1_first_column
#print axioms CubeToSU3.FlavourA4.tm1_sin_sq_theta12
#print axioms CubeToSU3.FlavourA4.flavour_step_summary

-- FlyingStar (added): 玄空飛星, 下卦 and 替卦 boards as elements of D₉ × D₉; Lean core only
-- FlyingStar: 94 theorems
#print axioms CubeToSU3.FlyingStar.act_mul
#print axioms CubeToSU3.FlyingStar.act_center
#print axioms CubeToSU3.FlyingStar.act_one
#print axioms CubeToSU3.FlyingStar.act_heshi
#print axioms CubeToSU3.FlyingStar.act_step
#print axioms CubeToSU3.FlyingStar.one_mul'
#print axioms CubeToSU3.FlyingStar.mul_one'
#print axioms CubeToSU3.FlyingStar.inv_mul'
#print axioms CubeToSU3.FlyingStar.mul_inv'
#print axioms CubeToSU3.FlyingStar.mul_assoc'
#print axioms CubeToSU3.FlyingStar.not_comm
#print axioms CubeToSU3.FlyingStar.act_faithful
#print axioms CubeToSU3.FlyingStar.mv_card
#print axioms CubeToSU3.FlyingStar.dihedral
#print axioms CubeToSU3.FlyingStar.ni_twice
#print axioms CubeToSU3.FlyingStar.nonagon_iff
#print axioms CubeToSU3.FlyingStar.nodup_prod
#print axioms CubeToSU3.FlyingStar.mv2_card
#print axioms CubeToSU3.FlyingStar.shan_param
#print axioms CubeToSU3.FlyingStar.board_center
#print axioms CubeToSU3.FlyingStar.sum_diff
#print axioms CubeToSU3.FlyingStar.stars_determine
#print axioms CubeToSU3.FlyingStar.yuan_dirs
#print axioms CubeToSU3.FlyingStar.isXia_iff
#print axioms CubeToSU3.FlyingStar.xia_144
#print axioms CubeToSU3.FlyingStar.xia_no_one
#print axioms CubeToSU3.FlyingStar.xia_products
#print axioms CubeToSU3.FlyingStar.xia_not_closed
#print axioms CubeToSU3.FlyingStar.Gen.pw2
#print axioms CubeToSU3.FlyingStar.gen_all
#print axioms CubeToSU3.FlyingStar.xia_generates
#print axioms CubeToSU3.FlyingStar.act_inv
#print axioms CubeToSU3.FlyingStar.line_opp
#print axioms CubeToSU3.FlyingStar.line_same
#print axioms CubeToSU3.FlyingStar.occ_iff
#print axioms CubeToSU3.FlyingStar.countP_cross
#print axioms CubeToSU3.FlyingStar.sum_diff_perm
#print axioms CubeToSU3.FlyingStar.occ_formula
#print axioms CubeToSU3.FlyingStar.xia_sigma_delta
#print axioms CubeToSU3.FlyingStar.xia_8k9
#print axioms CubeToSU3.FlyingStar.k_values
#print axioms CubeToSU3.FlyingStar.xia_73_41
#print axioms CubeToSU3.FlyingStar.N_range
#print axioms CubeToSU3.FlyingStar.N_cuo
#print axioms CubeToSU3.FlyingStar.ax_is_S3
#print axioms CubeToSU3.FlyingStar.cact_mul
#print axioms CubeToSU3.FlyingStar.cact_faithful
#print axioms CubeToSU3.FlyingStar.cub_card
#print axioms CubeToSU3.FlyingStar.cact_one_cuo
#print axioms CubeToSU3.FlyingStar.cub_sym
#print axioms CubeToSU3.FlyingStar.cube_syms
#print axioms CubeToSU3.FlyingStar.shared_only_two
#print axioms CubeToSU3.FlyingStar.cub_orders
#print axioms CubeToSU3.FlyingStar.cub_cycles
#print axioms CubeToSU3.FlyingStar.cub_nine
#print axioms CubeToSU3.FlyingStar.hom_one
#print axioms CubeToSU3.FlyingStar.hom_pw
#print axioms CubeToSU3.FlyingStar.step_cubed
#print axioms CubeToSU3.FlyingStar.no_embedding
#print axioms CubeToSU3.FlyingStar.P_table
#print axioms CubeToSU3.FlyingStar.order_three
#print axioms CubeToSU3.FlyingStar.shadow_act
#print axioms CubeToSU3.FlyingStar.shadow_S3
#print axioms CubeToSU3.FlyingStar.shadow_fiber
#print axioms CubeToSU3.FlyingStar.cube_S3
#print axioms CubeToSU3.FlyingStar.refl_swap
#print axioms CubeToSU3.FlyingStar.swaps_generate
#print axioms CubeToSU3.FlyingStar.conj_facts
#print axioms CubeToSU3.FlyingStar.keep_heshi
#print axioms CubeToSU3.FlyingStar.keep_shadow
#print axioms CubeToSU3.FlyingStar.ax_false
#print axioms CubeToSU3.FlyingStar.each_link_exists
#print axioms CubeToSU3.FlyingStar.tau_spec
#print axioms CubeToSU3.FlyingStar.example_zi_8
#print axioms CubeToSU3.FlyingStar.changed_13
#print axioms CubeToSU3.FlyingStar.tau_image
#print axioms CubeToSU3.FlyingStar.never_348
#print axioms CubeToSU3.FlyingStar.tau_not_injective
#print axioms CubeToSU3.FlyingStar.tau_not_move
#print axioms CubeToSU3.FlyingStar.tau_not_cube
#print axioms CubeToSU3.FlyingStar.tau_breaks_classes
#print axioms CubeToSU3.FlyingStar.tau_heshi
#print axioms CubeToSU3.FlyingStar.ti_breaks_identities
#print axioms CubeToSU3.FlyingStar.isTi_iff
#print axioms CubeToSU3.FlyingStar.ti_114
#print axioms CubeToSU3.FlyingStar.ti_no_one
#print axioms CubeToSU3.FlyingStar.ti_not_closed
#print axioms CubeToSU3.FlyingStar.ti_generates
#print axioms CubeToSU3.FlyingStar.ti_sigma_delta
#print axioms CubeToSU3.FlyingStar.ti_counts
#print axioms CubeToSU3.FlyingStar.ti_vs_xia
#print axioms CubeToSU3.FlyingStar.xia_patterns
#print axioms CubeToSU3.FlyingStar.ti_patterns
#print axioms CubeToSU3.FlyingStar.wang_kept

-- MesonNonet (added): the six off-axis trigrams and the outer six mesons, D v = 2 wt; Lean core only
-- MesonNonet: 15 theorems
#print axioms CubeToSU3.MesonNonet.cuo_vtx
#print axioms CubeToSU3.MesonNonet.cuo_heshi
#print axioms CubeToSU3.MesonNonet.anti_wt
#print axioms CubeToSU3.MesonNonet.charges_ok
#print axioms CubeToSU3.MesonNonet.six
#print axioms CubeToSU3.MesonNonet.table_forced
#print axioms CubeToSU3.MesonNonet.center_iff
#print axioms CubeToSU3.MesonNonet.center_blind
#print axioms CubeToSU3.MesonNonet.bijective
#print axioms CubeToSU3.MesonNonet.heshi_is_anti
#print axioms CubeToSU3.MesonNonet.three_pairs
#print axioms CubeToSU3.MesonNonet.lab_all
#print axioms CubeToSU3.MesonNonet.any_labels
#print axioms CubeToSU3.MesonNonet.center_mismatch
#print axioms CubeToSU3.MesonNonet.flight_keeps_outer

-- RingNine (added): the 3-site ring spectrum of P + P² and D = P − P² inside the 9-site ring; Lean core only
-- RingNine: 28 theorems
#print axioms CubeToSU3.RingNine.cls_succ
#print axioms CubeToSU3.RingNine.cls_pred
#print axioms CubeToSU3.RingNine.cls_rep
#print axioms CubeToSU3.RingNine.pred_eq_two
#print axioms CubeToSU3.RingNine.shift_lift
#print axioms CubeToSU3.RingNine.sumOp_lift
#print axioms CubeToSU3.RingNine.difOp_lift
#print axioms CubeToSU3.RingNine.sum_lift
#print axioms CubeToSU3.RingNine.dif_lift
#print axioms CubeToSU3.RingNine.lift_injective
#print axioms CubeToSU3.RingNine.lift_iff_period
#print axioms CubeToSU3.RingNine.ten_sub
#print axioms CubeToSU3.RingNine.refl_swaps
#print axioms CubeToSU3.RingNine.refl_neg
#print axioms CubeToSU3.RingNine.z_mul
#print axioms CubeToSU3.RingNine.z_distinct
#print axioms CubeToSU3.RingNine.nine_waves_sum
#print axioms CubeToSU3.RingNine.nine_waves_dif
#print axioms CubeToSU3.RingNine.complete
#print axioms CubeToSU3.RingNine.sum_pairs
#print axioms CubeToSU3.RingNine.dif_split
#print axioms CubeToSU3.RingNine.three_levels
#print axioms CubeToSU3.RingNine.sqrt3
#print axioms CubeToSU3.RingNine.lift_wave
#print axioms CubeToSU3.RingNine.coincide_sum
#print axioms CubeToSU3.RingNine.coincide_dif
#print axioms CubeToSU3.RingNine.others_vanish
#print axioms CubeToSU3.RingNine.others_cubic

-- RootCycle (added): the three roots of E³ − 3E + 1 are cycled by E ↦ E² − 2, and ℤ[E] has exactly three ring endomorphisms
-- RootCycle: 30 theorems
#print axioms CubeToSU3.RootCycle.double_angle
#print axioms CubeToSU3.RootCycle.ring_cycle
#print axioms CubeToSU3.RootCycle.ring_distinct
#print axioms CubeToSU3.RootCycle.shared_fixed
#print axioms CubeToSU3.RootCycle.root_ok
#print axioms CubeToSU3.RootCycle.root_distinct
#print axioms CubeToSU3.RootCycle.root_step
#print axioms CubeToSU3.RootCycle.vieta
#print axioms CubeToSU3.RootCycle.decimals
#print axioms CubeToSU3.RootCycle.s_root
#print axioms CubeToSU3.RootCycle.s_int
#print axioms CubeToSU3.RootCycle.s_add
#print axioms CubeToSU3.RootCycle.s_mul
#print axioms CubeToSU3.RootCycle.s_three
#print axioms CubeToSU3.RootCycle.s_order
#print axioms CubeToSU3.RootCycle.s_fixed
#print axioms CubeToSU3.RootCycle.even_or
#print axioms CubeToSU3.RootCycle.size_zero
#print axioms CubeToSU3.RootCycle.no_zero_div
#print axioms CubeToSU3.RootCycle.factor
#print axioms CubeToSU3.RootCycle.eq_of_sub
#print axioms CubeToSU3.RootCycle.roots_three
#print axioms CubeToSU3.RootCycle.hom_nat
#print axioms CubeToSU3.RootCycle.hom_int
#print axioms CubeToSU3.RootCycle.expand
#print axioms CubeToSU3.RootCycle.pow_hom
#print axioms CubeToSU3.RootCycle.pow_root
#print axioms CubeToSU3.RootCycle.aut_exact
#print axioms CubeToSU3.RootCycle.pow_add
#print axioms CubeToSU3.RootCycle.pow_distinct
