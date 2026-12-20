/-
  Exhaustive kernel axiom inventory for SeamIsotropy (Lean v4.35.0).
  Covers 100% of public theorems and public source definitions/structures/
  constructors across all 13 SeamIsotropy submodules, followed by a fail-closed
  environment-wide Lean.collectAxioms sweep over ALL SeamIsotropy.* constants
  (including private and compiler-auxiliary declarations) with dynamic public
  counting and exact set-equality cross-checking against the listed inventory,
  verifying that every constant lies strictly within [propext, Quot.sound].
-/
import Lean
import SeamIsotropy

-- SeamIsotropy.BitSpace (40 theorems, 15 defs/types)
#print axioms SeamIsotropy.Mat
#print axioms SeamIsotropy.Vec
#print axioms SeamIsotropy.beqFin
#print axioms SeamIsotropy.beqFin_comm
#print axioms SeamIsotropy.beqFin_false_iff
#print axioms SeamIsotropy.beqFin_self
#print axioms SeamIsotropy.beqFin_true_iff
#print axioms SeamIsotropy.countFin
#print axioms SeamIsotropy.countFin_congr
#print axioms SeamIsotropy.countFin_delta
#print axioms SeamIsotropy.countFin_false
#print axioms SeamIsotropy.countFin_le
#print axioms SeamIsotropy.countFin_le_n
#print axioms SeamIsotropy.countFin_or_le
#print axioms SeamIsotropy.countFin_true
#print axioms SeamIsotropy.findFin
#print axioms SeamIsotropy.findFin_none
#print axioms SeamIsotropy.findFin_some
#print axioms SeamIsotropy.unitVec
#print axioms SeamIsotropy.vand
#print axioms SeamIsotropy.vbeq
#print axioms SeamIsotropy.vbeq_false_iff
#print axioms SeamIsotropy.vbeq_true_iff
#print axioms SeamIsotropy.vdot
#print axioms SeamIsotropy.vdot_comm
#print axioms SeamIsotropy.vdot_one_left
#print axioms SeamIsotropy.vdot_self
#print axioms SeamIsotropy.vdot_vxor_left
#print axioms SeamIsotropy.vdot_vxor_right
#print axioms SeamIsotropy.vone
#print axioms SeamIsotropy.vtriple
#print axioms SeamIsotropy.vtriple_eq_vdot_vand
#print axioms SeamIsotropy.vtriple_one_left
#print axioms SeamIsotropy.vtriple_symm_12
#print axioms SeamIsotropy.vtriple_symm_23
#print axioms SeamIsotropy.vtriple_vxor_left
#print axioms SeamIsotropy.vweight
#print axioms SeamIsotropy.vweight_vand_add_vxor
#print axioms SeamIsotropy.vxor
#print axioms SeamIsotropy.vxor_assoc
#print axioms SeamIsotropy.vxor_comm
#print axioms SeamIsotropy.vxor_self
#print axioms SeamIsotropy.vxor_zero_left
#print axioms SeamIsotropy.vxor_zero_right
#print axioms SeamIsotropy.vzero
#print axioms SeamIsotropy.xorFin
#print axioms SeamIsotropy.xorFin_and_left
#print axioms SeamIsotropy.xorFin_and_right
#print axioms SeamIsotropy.xorFin_congr
#print axioms SeamIsotropy.xorFin_delta_left
#print axioms SeamIsotropy.xorFin_delta_right
#print axioms SeamIsotropy.xorFin_eq_countFin_mod2
#print axioms SeamIsotropy.xorFin_false
#print axioms SeamIsotropy.xorFin_swap
#print axioms SeamIsotropy.xorFin_xor

-- SeamIsotropy.ParityMoments (24 theorems, 14 defs/types)
#print axioms SeamIsotropy.Alt3Form
#print axioms SeamIsotropy.Alt3Form.alt12
#print axioms SeamIsotropy.Alt3Form.eval
#print axioms SeamIsotropy.Alt3Form.mk
#print axioms SeamIsotropy.Alt3Form.sym12
#print axioms SeamIsotropy.Alt3Form.sym23
#print axioms SeamIsotropy.IsNonClifford
#print axioms SeamIsotropy.IsPureCubicList
#print axioms SeamIsotropy.RepresentsMoments
#print axioms SeamIsotropy.RepresentsPureCubic
#print axioms SeamIsotropy.dropZero
#print axioms SeamIsotropy.dropZero_cons_zero_length
#print axioms SeamIsotropy.dropZero_length_le
#print axioms SeamIsotropy.even_pure_cubic_shrink
#print axioms SeamIsotropy.min_pure_cubic_length_odd
#print axioms SeamIsotropy.moment1
#print axioms SeamIsotropy.moment1_append
#print axioms SeamIsotropy.moment1_dropZero
#print axioms SeamIsotropy.moment1_shift
#print axioms SeamIsotropy.moment2
#print axioms SeamIsotropy.moment2_append
#print axioms SeamIsotropy.moment2_diag
#print axioms SeamIsotropy.moment2_dropZero
#print axioms SeamIsotropy.moment2_shift
#print axioms SeamIsotropy.moment3
#print axioms SeamIsotropy.moment3_append
#print axioms SeamIsotropy.moment3_diag_12
#print axioms SeamIsotropy.moment3_dropZero
#print axioms SeamIsotropy.moment3_shift
#print axioms SeamIsotropy.non_clifford_nonempty
#print axioms SeamIsotropy.oddBool
#print axioms SeamIsotropy.oddBool_even
#print axioms SeamIsotropy.oddBool_succ
#print axioms SeamIsotropy.oddBool_zero
#print axioms SeamIsotropy.shiftList
#print axioms SeamIsotropy.shiftList_length
#print axioms SeamIsotropy.shift_preserves_pure_cubic_even
#print axioms SeamIsotropy.shrinkEvenPureCubic

-- SeamIsotropy.RectGaussian (31 theorems, 19 defs/types)
#print axioms SeamIsotropy.KernelCert
#print axioms SeamIsotropy.KernelCert.basis
#print axioms SeamIsotropy.KernelCert.basis_free_diag
#print axioms SeamIsotropy.KernelCert.basis_support_pivot
#print axioms SeamIsotropy.KernelCert.coord
#print axioms SeamIsotropy.KernelCert.coord_def
#print axioms SeamIsotropy.KernelCert.coord_left_inverse
#print axioms SeamIsotropy.KernelCert.free
#print axioms SeamIsotropy.KernelCert.freeCols
#print axioms SeamIsotropy.KernelCert.freeCols_inj
#print axioms SeamIsotropy.KernelCert.freeCols_not_pivot
#print axioms SeamIsotropy.KernelCert.isPivot
#print axioms SeamIsotropy.KernelCert.kernel_complete
#print axioms SeamIsotropy.KernelCert.kernel_sound
#print axioms SeamIsotropy.KernelCert.mk
#print axioms SeamIsotropy.KernelCert.pivot_count
#print axioms SeamIsotropy.KernelCert.rank
#print axioms SeamIsotropy.KernelCert.rank_le_rows
#print axioms SeamIsotropy.KernelCert.size_eq
#print axioms SeamIsotropy.countFin_clear_true
#print axioms SeamIsotropy.countFin_ge_of_inj
#print axioms SeamIsotropy.countFin_set_true
#print axioms SeamIsotropy.extendKernelCert
#print axioms SeamIsotropy.idMat
#print axioms SeamIsotropy.kernelCertZero
#print axioms SeamIsotropy.matMulRect
#print axioms SeamIsotropy.matMulRect_assoc
#print axioms SeamIsotropy.matMulRect_id_left
#print axioms SeamIsotropy.matMulRect_id_right
#print axioms SeamIsotropy.matMulRect_vec
#print axioms SeamIsotropy.matNullity
#print axioms SeamIsotropy.matRank
#print axioms SeamIsotropy.matRank_le_cols
#print axioms SeamIsotropy.matRank_le_rows
#print axioms SeamIsotropy.matRank_mul_le_right
#print axioms SeamIsotropy.matRank_trans
#print axioms SeamIsotropy.matRank_trans_le
#print axioms SeamIsotropy.matTrans
#print axioms SeamIsotropy.matVecMul
#print axioms SeamIsotropy.matVecMul_id
#print axioms SeamIsotropy.matVecMul_vxor
#print axioms SeamIsotropy.matVecMul_zero
#print axioms SeamIsotropy.rank_le_of_kernel_sub
#print axioms SeamIsotropy.rank_nullity_rect
#print axioms SeamIsotropy.rref_kernel_basis
#print axioms SeamIsotropy.skipFin
#print axioms SeamIsotropy.skipFin_inj
#print axioms SeamIsotropy.skipFin_ne
#print axioms SeamIsotropy.xorFin_skip
#print axioms SeamIsotropy.zeroMat

-- SeamIsotropy.SelfDualEmbedding (54 theorems, 18 defs/types)
#print axioms SeamIsotropy.Alt3Form.evalLin
#print axioms SeamIsotropy.HasMinDualDistGe4
#print axioms SeamIsotropy.IsNonDegenerate
#print axioms SeamIsotropy.IsReducedParityList
#print axioms SeamIsotropy.IsSelfOrthogonal
#print axioms SeamIsotropy.SelfDualCode
#print axioms SeamIsotropy.SelfDualCode.G
#print axioms SeamIsotropy.SelfDualCode.HasMinDistGe4
#print axioms SeamIsotropy.SelfDualCode.full_rank
#print axioms SeamIsotropy.SelfDualCode.mk
#print axioms SeamIsotropy.SelfDualCode.self_orth
#print axioms SeamIsotropy.all_ones_in_radical
#print axioms SeamIsotropy.appendRow
#print axioms SeamIsotropy.blockDiagMat
#print axioms SeamIsotropy.canonical_quotient_puncture_independent
#print axioms SeamIsotropy.codeForm
#print axioms SeamIsotropy.codeForm_shift_c1
#print axioms SeamIsotropy.coeffInRowSpan
#print axioms SeamIsotropy.coeffInRowSpan_sound
#print axioms SeamIsotropy.decomposable_has_radical
#print axioms SeamIsotropy.evalLin_from_parity_list
#print axioms SeamIsotropy.exists_nonzero_ker
#print axioms SeamIsotropy.exists_skipFin_eq
#print axioms SeamIsotropy.extend_self_orth_multi
#print axioms SeamIsotropy.extend_self_orth_step
#print axioms SeamIsotropy.in_rowSpan_of_rank_eq
#print axioms SeamIsotropy.ker_appendRow_sub
#print axioms SeamIsotropy.kernel_trivial_of_nullity_zero
#print axioms SeamIsotropy.listToMat
#print axioms SeamIsotropy.matRank_le_appendRow
#print axioms SeamIsotropy.matToList
#print axioms SeamIsotropy.matToList_get
#print axioms SeamIsotropy.matToList_length
#print axioms SeamIsotropy.minimal_parity_list_is_reduced
#print axioms SeamIsotropy.moment1_eq_xorFin_listToMat
#print axioms SeamIsotropy.moment1_matToList
#print axioms SeamIsotropy.moment1_removeAt
#print axioms SeamIsotropy.moment2_eq_xorFin_listToMat
#print axioms SeamIsotropy.moment2_matToList
#print axioms SeamIsotropy.moment2_removeAt
#print axioms SeamIsotropy.moment3_eq_xorFin_listToMat
#print axioms SeamIsotropy.moment3_matToList
#print axioms SeamIsotropy.moment3_removeAt
#print axioms SeamIsotropy.nondegenerate_full_col_rank
#print axioms SeamIsotropy.op5_tight_iff_self_dual_d4
#print axioms SeamIsotropy.parity_set_to_self_dual_embedding
#print axioms SeamIsotropy.punctureVec
#print axioms SeamIsotropy.removeAt
#print axioms SeamIsotropy.removeAt_get_lt
#print axioms SeamIsotropy.removeAt_length
#print axioms SeamIsotropy.rowCombo
#print axioms SeamIsotropy.rowCombo_unit
#print axioms SeamIsotropy.rowCombo_vxor
#print axioms SeamIsotropy.rowCombo_zero
#print axioms SeamIsotropy.self_dual_contains_vone
#print axioms SeamIsotropy.self_dual_min_dist_codeword
#print axioms SeamIsotropy.self_dual_rowCombo_inj
#print axioms SeamIsotropy.self_dual_rowSpan_eq_ker
#print axioms SeamIsotropy.self_dual_subspace_to_parity_set
#print axioms SeamIsotropy.self_orth_ker
#print axioms SeamIsotropy.self_orth_rowCombo
#print axioms SeamIsotropy.self_orth_vone_in_ker
#print axioms SeamIsotropy.solve_rect_full_rank
#print axioms SeamIsotropy.universal_d4_of_minimal_tight
#print axioms SeamIsotropy.vdot_rowCombo_left
#print axioms SeamIsotropy.vdot_vxor_two_units
#print axioms SeamIsotropy.vweight_two_indices
#print axioms SeamIsotropy.vweight_vxor_two_units
#print axioms SeamIsotropy.xorFin_cast
#print axioms SeamIsotropy.xorFin_cons
#print axioms SeamIsotropy.xorFin_eq_zero_of_len_zero
#print axioms SeamIsotropy.xorFin_support_two

-- SeamIsotropy.LineCubicAllN (17 theorems, 15 defs/types)
#print axioms SeamIsotropy.InCubicRadical
#print axioms SeamIsotropy.LineCert
#print axioms SeamIsotropy.LineCert.len_eq
#print axioms SeamIsotropy.LineCert.mk
#print axioms SeamIsotropy.LineCert.parities
#print axioms SeamIsotropy.LineCert.parities_len
#print axioms SeamIsotropy.LineCert.rep
#print axioms SeamIsotropy.LineCert.tailRest
#print axioms SeamIsotropy.buildLineCert
#print axioms SeamIsotropy.ccz7
#print axioms SeamIsotropy.det3Bool
#print axioms SeamIsotropy.embed2
#print axioms SeamIsotropy.embed2List
#print axioms SeamIsotropy.embed2List_length
#print axioms SeamIsotropy.isConsecTriple
#print axioms SeamIsotropy.isConsecTriple_alt12
#print axioms SeamIsotropy.isConsecTriple_shift2
#print axioms SeamIsotropy.isConsecTriple_sym12
#print axioms SeamIsotropy.isConsecTriple_sym23
#print axioms SeamIsotropy.isConsecTriple_true_iff
#print axioms SeamIsotropy.lineCert3
#print axioms SeamIsotropy.lineCert6
#print axioms SeamIsotropy.lineCubic
#print axioms SeamIsotropy.lineCubic_radical_zero
#print axioms SeamIsotropy.line_cubic_tight_all_n
#print axioms SeamIsotropy.moment1_ccz7
#print axioms SeamIsotropy.moment1_embed2List
#print axioms SeamIsotropy.moment2_ccz7
#print axioms SeamIsotropy.moment2_embed2List
#print axioms SeamIsotropy.moment3_ccz7
#print axioms SeamIsotropy.moment3_embed2List
#print axioms SeamIsotropy.stepLineCert

-- SeamIsotropy.SliceRankGriesmer (75 theorems, 26 defs/types)
#print axioms SeamIsotropy.DivisionAlg
#print axioms SeamIsotropy.DivisionAlg.mk
#print axioms SeamIsotropy.DivisionAlg.mul
#print axioms SeamIsotropy.DivisionAlg.mul_assoc
#print axioms SeamIsotropy.DivisionAlg.mul_comm
#print axioms SeamIsotropy.DivisionAlg.mul_xor_left
#print axioms SeamIsotropy.DivisionAlg.mul_xor_right
#print axioms SeamIsotropy.DivisionAlg.mul_zero_left
#print axioms SeamIsotropy.DivisionAlg.mul_zero_right
#print axioms SeamIsotropy.DivisionAlg.no_zero_div
#print axioms SeamIsotropy.DivisionAlg.tr
#print axioms SeamIsotropy.DivisionAlg.tr_mul_zero_iff
#print axioms SeamIsotropy.DivisionAlg.tr_nondeg
#print axioms SeamIsotropy.DivisionAlg.tr_xor
#print axioms SeamIsotropy.DivisionAlg.tr_zero
#print axioms SeamIsotropy.activeList
#print axioms SeamIsotropy.activeList_length
#print axioms SeamIsotropy.activeList_true
#print axioms SeamIsotropy.activeList_true_nat
#print axioms SeamIsotropy.block0
#print axioms SeamIsotropy.block1
#print axioms SeamIsotropy.block2
#print axioms SeamIsotropy.ceilDiv2
#print axioms SeamIsotropy.ceilLog2
#print axioms SeamIsotropy.ceilLog2Aux
#print axioms SeamIsotropy.ceilLog2Aux_le
#print axioms SeamIsotropy.ceilLog2Aux_pow
#print axioms SeamIsotropy.ceilLog2_le_of_pow
#print axioms SeamIsotropy.ceilLog2_pos
#print axioms SeamIsotropy.ceilLog2_pow
#print axioms SeamIsotropy.codeContractMat
#print axioms SeamIsotropy.code_krawtchouk_k1_zero
#print axioms SeamIsotropy.contractMat
#print axioms SeamIsotropy.contractMat_fieldTrace_vec
#print axioms SeamIsotropy.contractMat_from_parity_list
#print axioms SeamIsotropy.countFin_activeList
#print axioms SeamIsotropy.countVecBool
#print axioms SeamIsotropy.countVecBool_add_not
#print axioms SeamIsotropy.countVecBool_congr
#print axioms SeamIsotropy.countVecBool_false
#print axioms SeamIsotropy.countVecBool_true
#print axioms SeamIsotropy.countVecBool_xor_shift
#print axioms SeamIsotropy.existsVec
#print axioms SeamIsotropy.existsVec_none
#print axioms SeamIsotropy.existsVec_some
#print axioms SeamIsotropy.exists_min_weight_codeword
#print axioms SeamIsotropy.fieldTraceCubic
#print axioms SeamIsotropy.fieldTraceCubic_defect_lower_bound
#print axioms SeamIsotropy.fieldTraceCubic_rank_ge_2k
#print axioms SeamIsotropy.fieldTraceEval
#print axioms SeamIsotropy.fieldTraceLin
#print axioms SeamIsotropy.fieldTraceLin_sym13
#print axioms SeamIsotropy.fieldTraceLin_xor_left
#print axioms SeamIsotropy.fieldTraceLin_zero_left
#print axioms SeamIsotropy.floorDiv2Sum
#print axioms SeamIsotropy.floorDiv2Sum_exact_popCount
#print axioms SeamIsotropy.floorDiv2Sum_zero
#print axioms SeamIsotropy.gf4Alg
#print axioms SeamIsotropy.gf4_defect_lower_bound
#print axioms SeamIsotropy.griesmerSum
#print axioms SeamIsotropy.griesmerSum_exact_popCount
#print axioms SeamIsotropy.griesmerSum_ge_len
#print axioms SeamIsotropy.griesmerSum_ge_two_mul_sub_two
#print axioms SeamIsotropy.griesmerSum_mono
#print axioms SeamIsotropy.griesmerSum_split
#print axioms SeamIsotropy.griesmerSum_succ_eq_floorDiv2Sum
#print axioms SeamIsotropy.griesmerSum_zero_d
#print axioms SeamIsotropy.griesmer_bound_f2
#print axioms SeamIsotropy.linear_vec_expand
#print axioms SeamIsotropy.macwilliams_n6_a4_eq_10
#print axioms SeamIsotropy.macwilliams_n6_a4_ge_10
#print axioms SeamIsotropy.macwilliams_n7_a4_ge_9
#print axioms SeamIsotropy.mod4_parity_dichotomy
#print axioms SeamIsotropy.nat_le_two_pow
#print axioms SeamIsotropy.popCountAux
#print axioms SeamIsotropy.popCountAux_extra_fuel
#print axioms SeamIsotropy.popCountAux_ge
#print axioms SeamIsotropy.popCountNat
#print axioms SeamIsotropy.popCountNat_le
#print axioms SeamIsotropy.popCountNat_succ
#print axioms SeamIsotropy.popCountNat_two_mul_add_one
#print axioms SeamIsotropy.popCountNat_zero
#print axioms SeamIsotropy.rank_lt_of_strict_kernel_sub
#print axioms SeamIsotropy.self_dual_contract_rank_formula
#print axioms SeamIsotropy.self_dual_contract_rank_saturation
#print axioms SeamIsotropy.subcodeSuppMat
#print axioms SeamIsotropy.sumVecInt
#print axioms SeamIsotropy.sumVecInt_add
#print axioms SeamIsotropy.sumVecInt_char_nonzero
#print axioms SeamIsotropy.sumVecInt_char_zero
#print axioms SeamIsotropy.sumVecInt_congr
#print axioms SeamIsotropy.two_k_add_1_lt_pow_3k
#print axioms SeamIsotropy.two_k_add_2_le_pow_k_add_1
#print axioms SeamIsotropy.uniform_rank_2k_defect
#print axioms SeamIsotropy.uniform_rank_2k_defect_exact
#print axioms SeamIsotropy.vcons
#print axioms SeamIsotropy.vweight_add_vxor_split
#print axioms SeamIsotropy.vweight_vxor_mod4_of_orth
#print axioms SeamIsotropy.wt_ge_rank_add_two
#print axioms SeamIsotropy.wt_ge_rank_add_two_of_nonzero
#print axioms SeamIsotropy.xorFin_activeList

-- SeamIsotropy.TriorthogonalBridge (6 theorems, 4 defs/types)
#print axioms SeamIsotropy.IsIsotropic2
#print axioms SeamIsotropy.IsIsotropic3
#print axioms SeamIsotropy.IsTriorthogonalCode
#print axioms SeamIsotropy.imgCode
#print axioms SeamIsotropy.iso2_iff_schur_sq_in_Cp
#print axioms SeamIsotropy.iso2_iff_schur_sq_in_dual
#print axioms SeamIsotropy.iso3_iff_triorthogonal
#print axioms SeamIsotropy.pure_cubic_colCode_self_orth
#print axioms SeamIsotropy.rowCombo_imgCode
#print axioms SeamIsotropy.wt4_disjoint_in_2iso

-- SeamIsotropy.WitnessCerts (51 theorems, 69 defs/types)
#print axioms SeamIsotropy.G24Code
#print axioms SeamIsotropy.G24_gens
#print axioms SeamIsotropy.addHist
#print axioms SeamIsotropy.allFin
#print axioms SeamIsotropy.allFin_true_iff
#print axioms SeamIsotropy.bitOf
#print axioms SeamIsotropy.cert_golay_G24_dmin_ge_8
#print axioms SeamIsotropy.cert_golay_G24_puncture_match
#print axioms SeamIsotropy.cert_golay_g22_dmin_ge_6
#print axioms SeamIsotropy.cert_golay_g22_puncture_match
#print axioms SeamIsotropy.cert_n10_golay_g22_parity_set
#print axioms SeamIsotropy.cert_n11_golay_G24_parity_set
#print axioms SeamIsotropy.cert_n6_D2
#print axioms SeamIsotropy.cert_n6_GF4
#print axioms SeamIsotropy.cert_n6_tri
#print axioms SeamIsotropy.cert_n7_D2_ext2
#print axioms SeamIsotropy.cert_n7_Fano
#print axioms SeamIsotropy.cert_n7_G2_octonion
#print axioms SeamIsotropy.cert_n7_GF4_ext
#print axioms SeamIsotropy.cert_n7_factor_sp6
#print axioms SeamIsotropy.cert_n7_line
#print axioms SeamIsotropy.cert_n8_h18
#print axioms SeamIsotropy.cert_n8_i18_1
#print axioms SeamIsotropy.cert_n9_D3
#print axioms SeamIsotropy.cert_n9_c20_3
#print axioms SeamIsotropy.cert_n9_c20_4
#print axioms SeamIsotropy.cert_n9_d20_plus
#print axioms SeamIsotropy.cert_n9_j20
#print axioms SeamIsotropy.cert_n9_line
#print axioms SeamIsotropy.checkPunctureMatch
#print axioms SeamIsotropy.checkPureCubicMask
#print axioms SeamIsotropy.checkReducedMask
#print axioms SeamIsotropy.checkRepMask
#print axioms SeamIsotropy.checkRowsDiv4
#print axioms SeamIsotropy.checkSelfOrthGens
#print axioms SeamIsotropy.checkSysIdent
#print axioms SeamIsotropy.checkSysWeights123
#print axioms SeamIsotropy.contractMat_W_cross_ext
#print axioms SeamIsotropy.contractMat_f8
#print axioms SeamIsotropy.edgesToAlt3
#print axioms SeamIsotropy.edges_n6_D2
#print axioms SeamIsotropy.edges_n6_GF4
#print axioms SeamIsotropy.edges_n6_tri
#print axioms SeamIsotropy.edges_n7_D2ext2
#print axioms SeamIsotropy.edges_n7_Fano
#print axioms SeamIsotropy.edges_n7_G2
#print axioms SeamIsotropy.edges_n7_GF4ext
#print axioms SeamIsotropy.edges_n7_factor
#print axioms SeamIsotropy.edges_n7_line
#print axioms SeamIsotropy.edges_n8_W_cross_ext
#print axioms SeamIsotropy.edges_n8_h18
#print axioms SeamIsotropy.edges_n8_i18_1
#print axioms SeamIsotropy.edges_n9_D3
#print axioms SeamIsotropy.edges_n9_c20_3
#print axioms SeamIsotropy.edges_n9_c20_4
#print axioms SeamIsotropy.edges_n9_d20p
#print axioms SeamIsotropy.edges_n9_j20
#print axioms SeamIsotropy.edges_n9_line
#print axioms SeamIsotropy.g22Code
#print axioms SeamIsotropy.g22_gens
#print axioms SeamIsotropy.gensToMat
#print axioms SeamIsotropy.histOfRank
#print axioms SeamIsotropy.isPureCubic_of_checkMask
#print axioms SeamIsotropy.isReduced_of_checkMask
#print axioms SeamIsotropy.isSelfOrth_of_checkGens
#print axioms SeamIsotropy.isSysIdent_of_check
#print axioms SeamIsotropy.listRowRankAux
#print axioms SeamIsotropy.maskListToVecList
#print axioms SeamIsotropy.maskListToVecList_get
#print axioms SeamIsotropy.maskListToVecList_length
#print axioms SeamIsotropy.maskToVec
#print axioms SeamIsotropy.maskToVec_eq_iff_mod
#print axioms SeamIsotropy.mask_n10_g22
#print axioms SeamIsotropy.mask_n11_G24
#print axioms SeamIsotropy.mask_n6_D2
#print axioms SeamIsotropy.mask_n6_GF4
#print axioms SeamIsotropy.mask_n6_tri
#print axioms SeamIsotropy.mask_n7_D2ext2
#print axioms SeamIsotropy.mask_n7_Fano
#print axioms SeamIsotropy.mask_n7_G2
#print axioms SeamIsotropy.mask_n7_GF4ext
#print axioms SeamIsotropy.mask_n7_factor
#print axioms SeamIsotropy.mask_n7_line
#print axioms SeamIsotropy.mask_n8_h18
#print axioms SeamIsotropy.mask_n8_i18_1
#print axioms SeamIsotropy.mask_n9_D3
#print axioms SeamIsotropy.mask_n9_c20_3
#print axioms SeamIsotropy.mask_n9_c20_4
#print axioms SeamIsotropy.mask_n9_d20p
#print axioms SeamIsotropy.mask_n9_j20
#print axioms SeamIsotropy.mask_n9_line
#print axioms SeamIsotropy.memTriple
#print axioms SeamIsotropy.moment1Mask
#print axioms SeamIsotropy.moment1_maskList
#print axioms SeamIsotropy.moment2Mask
#print axioms SeamIsotropy.moment2_maskList
#print axioms SeamIsotropy.moment2_sym12
#print axioms SeamIsotropy.moment3Mask
#print axioms SeamIsotropy.moment3_maskList
#print axioms SeamIsotropy.moment3_sym12
#print axioms SeamIsotropy.moment3_sym23
#print axioms SeamIsotropy.n8_f8_and_W_cross_ext_same_rank_hist
#print axioms SeamIsotropy.nat_beq_comm
#print axioms SeamIsotropy.popWeightMask
#print axioms SeamIsotropy.punctureMatch_of_check
#print axioms SeamIsotropy.rankHistBool8
#print axioms SeamIsotropy.representsPureCubic_of_checkMask
#print axioms SeamIsotropy.rows_div4_of_check
#print axioms SeamIsotropy.sort3
#print axioms SeamIsotropy.sort3_sym12
#print axioms SeamIsotropy.sort3_sym23
#print axioms SeamIsotropy.sysIdent_full_rank
#print axioms SeamIsotropy.sys_doubly_even_dmin_ge_8
#print axioms SeamIsotropy.sys_self_dual_dmin_ge_6
#print axioms SeamIsotropy.sys_weights_of_check
#print axioms SeamIsotropy.vdotMask
#print axioms SeamIsotropy.vweight_one_eq_unit
#print axioms SeamIsotropy.vweight_three_decomp
#print axioms SeamIsotropy.xorFin_eq_moment3Mask
#print axioms SeamIsotropy.xorRows

-- SeamIsotropy.Z8Ring (53 theorems, 39 defs/types)
#print axioms SeamIsotropy.Z8
#print axioms SeamIsotropy.Z8.a0
#print axioms SeamIsotropy.Z8.a1
#print axioms SeamIsotropy.Z8.a2
#print axioms SeamIsotropy.Z8.a3
#print axioms SeamIsotropy.Z8.add
#print axioms SeamIsotropy.Z8.add_assoc
#print axioms SeamIsotropy.Z8.add_comm
#print axioms SeamIsotropy.Z8.add_mul
#print axioms SeamIsotropy.Z8.add_neg_self
#print axioms SeamIsotropy.Z8.add_zero
#print axioms SeamIsotropy.Z8.classify_h2
#print axioms SeamIsotropy.Z8.classify_h3
#print axioms SeamIsotropy.Z8.classify_h4
#print axioms SeamIsotropy.Z8.classify_h4_opt
#print axioms SeamIsotropy.Z8.conj
#print axioms SeamIsotropy.Z8.countFin8
#print axioms SeamIsotropy.Z8.countH4ByParity
#print axioms SeamIsotropy.Z8.decode4Omega
#print axioms SeamIsotropy.Z8.decode4Omega_eq_some_iff
#print axioms SeamIsotropy.Z8.decodeBasis4
#print axioms SeamIsotropy.Z8.decodeBasis4_eq_some_iff
#print axioms SeamIsotropy.Z8.evalH2
#print axioms SeamIsotropy.Z8.evalH3
#print axioms SeamIsotropy.Z8.evalH4
#print axioms SeamIsotropy.Z8.even_line_unit_sum_rigidity
#print axioms SeamIsotropy.Z8.h4SpecOpt
#print axioms SeamIsotropy.Z8.h4_case2_angle_law
#print axioms SeamIsotropy.Z8.h4_parity_counts
#print axioms SeamIsotropy.Z8.isValidH4Spec
#print axioms SeamIsotropy.Z8.mk
#print axioms SeamIsotropy.Z8.mk_eq
#print axioms SeamIsotropy.Z8.mul
#print axioms SeamIsotropy.Z8.mulOmega
#print axioms SeamIsotropy.Z8.mulOmega_eq_mul
#print axioms SeamIsotropy.Z8.mul_add
#print axioms SeamIsotropy.Z8.mul_assoc
#print axioms SeamIsotropy.Z8.mul_comm
#print axioms SeamIsotropy.Z8.mul_ofInt4_omegaPow_ne_zero
#print axioms SeamIsotropy.Z8.mul_omegaPow_cancel
#print axioms SeamIsotropy.Z8.mul_omegaPow_cancel_rev
#print axioms SeamIsotropy.Z8.mul_omegaPow_sumOmega
#print axioms SeamIsotropy.Z8.mul_one
#print axioms SeamIsotropy.Z8.mul_scaleInt_sqrt2_omegaPow
#print axioms SeamIsotropy.Z8.mul_zero
#print axioms SeamIsotropy.Z8.neg
#print axioms SeamIsotropy.Z8.normSq
#print axioms SeamIsotropy.Z8.odd_line_all_17
#print axioms SeamIsotropy.Z8.odd_line_unit_sum_rigidity
#print axioms SeamIsotropy.Z8.ofInt
#print axioms SeamIsotropy.Z8.omega
#print axioms SeamIsotropy.Z8.omegaPow
#print axioms SeamIsotropy.Z8.omegaPow_a0_eq_one_iff
#print axioms SeamIsotropy.Z8.omegaPow_a0_le_one
#print axioms SeamIsotropy.Z8.omegaPow_add
#print axioms SeamIsotropy.Z8.omegaPow_conj
#print axioms SeamIsotropy.Z8.omegaPow_inv_mul
#print axioms SeamIsotropy.Z8.omegaPow_mul_inv
#print axioms SeamIsotropy.Z8.omegaPow_normSq
#print axioms SeamIsotropy.Z8.omega_pow4
#print axioms SeamIsotropy.Z8.one
#print axioms SeamIsotropy.Z8.one_mul
#print axioms SeamIsotropy.Z8.pi_mul_cofactor
#print axioms SeamIsotropy.Z8.projSqrt2
#print axioms SeamIsotropy.Z8.projSqrt2_add
#print axioms SeamIsotropy.Z8.projSqrt2_omegaPow_eq_one_iff
#print axioms SeamIsotropy.Z8.projSqrt2_omegaPow_le_one
#print axioms SeamIsotropy.Z8.projSqrt2_sumOmega_le_len
#print axioms SeamIsotropy.Z8.scaleInt
#print axioms SeamIsotropy.Z8.scaleInt_eq_mul_ofInt
#print axioms SeamIsotropy.Z8.scaleInt_mul_omegaPow
#print axioms SeamIsotropy.Z8.sqrt2
#print axioms SeamIsotropy.Z8.sqrt2_sq
#print axioms SeamIsotropy.Z8.stepH
#print axioms SeamIsotropy.Z8.stepZ
#print axioms SeamIsotropy.Z8.sub
#print axioms SeamIsotropy.Z8.sumOmega
#print axioms SeamIsotropy.Z8.sumOmega_a0_le_len
#print axioms SeamIsotropy.Z8.sumOmega_a1_eq_count1
#print axioms SeamIsotropy.Z8.sumOmega_eq_ofInt_len_iff
#print axioms SeamIsotropy.Z8.targetBasis
#print axioms SeamIsotropy.Z8.two_term_sqrt2_iff
#print axioms SeamIsotropy.Z8.two_term_two_iff
#print axioms SeamIsotropy.Z8.two_term_zero_iff
#print axioms SeamIsotropy.Z8.valsOfParity
#print axioms SeamIsotropy.Z8.zero
#print axioms SeamIsotropy.Z8.zero_add
#print axioms SeamIsotropy.Z8.zero_mul
#print axioms SeamIsotropy.instDecidableEqZ8
#print axioms SeamIsotropy.instDecidableEqZ8.decEq
#print axioms SeamIsotropy.instReprZ8
#print axioms SeamIsotropy.instReprZ8.repr

-- SeamIsotropy.BucketSplice (29 theorems, 17 defs/types)
#print axioms SeamIsotropy.affine_xor_shift_bit
#print axioms SeamIsotropy.affine_xor_shift_phasePoly
#print axioms SeamIsotropy.base4
#print axioms SeamIsotropy.base4_moments
#print axioms SeamIsotropy.boolToInt
#print axioms SeamIsotropy.bucketParity
#print axioms SeamIsotropy.bucketParity_relations
#print axioms SeamIsotropy.bucketSplice
#print axioms SeamIsotropy.bucketSpliceRank4
#print axioms SeamIsotropy.bucket_parities_all_odd
#print axioms SeamIsotropy.bucket_splice_all_n
#print axioms SeamIsotropy.bucket_splice_pure_cubic_all_n
#print axioms SeamIsotropy.bucket_splice_rank4_all_n
#print axioms SeamIsotropy.classify4
#print axioms SeamIsotropy.coeffSum
#print axioms SeamIsotropy.even_nonzero_moment2_ge2
#print axioms SeamIsotropy.gadgetSplice
#print axioms SeamIsotropy.general_gadget_splice
#print axioms SeamIsotropy.k6Plain
#print axioms SeamIsotropy.k6Plain_moments
#print axioms SeamIsotropy.k6Sigma
#print axioms SeamIsotropy.k6Sigma_moments
#print axioms SeamIsotropy.linear_xor_shift_phasePoly
#print axioms SeamIsotropy.moment1_shift_even
#print axioms SeamIsotropy.moment2_shift_even
#print axioms SeamIsotropy.moment2_shift_even_m1_zero
#print axioms SeamIsotropy.moment3_shift_even_m1_zero
#print axioms SeamIsotropy.negateSignedList
#print axioms SeamIsotropy.negateSignedList_length
#print axioms SeamIsotropy.phasePoly
#print axioms SeamIsotropy.qPair
#print axioms SeamIsotropy.qPair_diag
#print axioms SeamIsotropy.qPair_self
#print axioms SeamIsotropy.qPair_symm
#print axioms SeamIsotropy.qRank4
#print axioms SeamIsotropy.qRank4_diag
#print axioms SeamIsotropy.qRank4_i0_i1
#print axioms SeamIsotropy.qRank4_symm
#print axioms SeamIsotropy.shiftSignedList
#print axioms SeamIsotropy.shiftSignedList_length
#print axioms SeamIsotropy.sigma4
#print axioms SeamIsotropy.wedge12
#print axioms SeamIsotropy.wedge12_congr_Q
#print axioms SeamIsotropy.wedge12_vxor_Q
#print axioms SeamIsotropy.wedge12_vxor_left
#print axioms SeamIsotropy.wedge12_zero_left

-- SeamIsotropy.QuadSplitting (27 theorems, 16 defs/types)
#print axioms SeamIsotropy.Distinct3
#print axioms SeamIsotropy.Distinct4
#print axioms SeamIsotropy.SymAlt2
#print axioms SeamIsotropy.SymAlt2.diag
#print axioms SeamIsotropy.SymAlt2.eval
#print axioms SeamIsotropy.SymAlt2.mk
#print axioms SeamIsotropy.SymAlt2.symm
#print axioms SeamIsotropy.case3GammaQ
#print axioms SeamIsotropy.case3GammaT
#print axioms SeamIsotropy.case3PairCoeff
#print axioms SeamIsotropy.case3Splice
#print axioms SeamIsotropy.case3_splice_all_n
#print axioms SeamIsotropy.h4_hybrid_switch_mod8_id
#print axioms SeamIsotropy.h4_nonconstant_affine_mod8_id
#print axioms SeamIsotropy.k2_deg4_cancel_cubic_all_n
#print axioms SeamIsotropy.k2_deg4_cancel_mod8
#print axioms SeamIsotropy.k3_parity_obstruction_all_n
#print axioms SeamIsotropy.prodDeg3
#print axioms SeamIsotropy.prodDeg3_sym12
#print axioms SeamIsotropy.prodDeg3_sym23
#print axioms SeamIsotropy.qDickson
#print axioms SeamIsotropy.qDickson_diag
#print axioms SeamIsotropy.qDickson_false_of_ne_block
#print axioms SeamIsotropy.qDickson_one
#print axioms SeamIsotropy.qDickson_pair_true
#print axioms SeamIsotropy.qDickson_symm
#print axioms SeamIsotropy.qDickson_two
#print axioms SeamIsotropy.qDickson_unique_partner
#print axioms SeamIsotropy.qDickson_zero
#print axioms SeamIsotropy.qStar
#print axioms SeamIsotropy.qStarDiag
#print axioms SeamIsotropy.quadSplitWitness
#print axioms SeamIsotropy.quad_product_splitting_all_n
#print axioms SeamIsotropy.quad_split_rank2
#print axioms SeamIsotropy.quad_split_rank4
#print axioms SeamIsotropy.quad_split_rank_ge6
#print axioms SeamIsotropy.rank4_support_of_wedge22_out
#print axioms SeamIsotropy.rank4_supported_prodDeg3_master
#print axioms SeamIsotropy.splitEllRank2
#print axioms SeamIsotropy.two_mul_xor_int
#print axioms SeamIsotropy.wedge12_sym12
#print axioms SeamIsotropy.wedge12_sym23
#print axioms SeamIsotropy.wedge22

-- SeamIsotropy.WireRankAndStrata (55 theorems, 17 defs/types)
#print axioms SeamIsotropy.HasRank
#print axioms SeamIsotropy.countVec
#print axioms SeamIsotropy.countVec_congr
#print axioms SeamIsotropy.countVec_false
#print axioms SeamIsotropy.countVec_partition
#print axioms SeamIsotropy.countVec_shift_inv
#print axioms SeamIsotropy.crossCommMat
#print axioms SeamIsotropy.crossCommMat_entry
#print axioms SeamIsotropy.findVec
#print axioms SeamIsotropy.findVec_none
#print axioms SeamIsotropy.findVec_some
#print axioms SeamIsotropy.h3_k1_general_joint_gram_bound
#print axioms SeamIsotropy.h3_k1_sharp_nu_bounds
#print axioms SeamIsotropy.h3_strong_op4_k0_all_n
#print axioms SeamIsotropy.h3_strong_op4_k1_all_n
#print axioms SeamIsotropy.h3_strong_op4_k1_general_moments
#print axioms SeamIsotropy.h3_transfer_phase_law
#print axioms SeamIsotropy.h4_case1_a2_zero_strong_op4
#print axioms SeamIsotropy.h4_case1_rank2k_sharp_nu_bound
#print axioms SeamIsotropy.h4_case2_k1_strong_op4
#print axioms SeamIsotropy.h4_case3_strong_op4
#print axioms SeamIsotropy.h4_k2_deg4_cancel_splice_all_n
#print axioms SeamIsotropy.h4_k2_joint_gram_surpluses
#print axioms SeamIsotropy.h4_k2_pf0_pf1_weak_op4_surpluses
#print axioms SeamIsotropy.hadamardWireUpdate
#print axioms SeamIsotropy.initVec
#print axioms SeamIsotropy.initVec_snoc
#print axioms SeamIsotropy.initWireMat
#print axioms SeamIsotropy.initWireMat_rank_one
#print axioms SeamIsotropy.joint_gram_rank_bound
#print axioms SeamIsotropy.kerSize
#print axioms SeamIsotropy.matRank_eq_cols_of_inj
#print axioms SeamIsotropy.matRank_eq_cols_of_left_inv
#print axioms SeamIsotropy.matRank_mul_le_left
#print axioms SeamIsotropy.matTrans_mul
#print axioms SeamIsotropy.matVec
#print axioms SeamIsotropy.matVecMul_vstackMat_zero_iff
#print axioms SeamIsotropy.matVec_hadamardWireUpdate
#print axioms SeamIsotropy.matVec_vxor
#print axioms SeamIsotropy.omegaPow_inj
#print axioms SeamIsotropy.rank_one_outer_product
#print axioms SeamIsotropy.rho_one_all_ranks_one
#print axioms SeamIsotropy.seamRank
#print axioms SeamIsotropy.seamRank_le_hadamard_rank
#print axioms SeamIsotropy.seamRank_one_hyperbolic_decomp
#print axioms SeamIsotropy.seamRank_symp_invariant
#print axioms SeamIsotropy.seamRank_zero_iff
#print axioms SeamIsotropy.snocVec
#print axioms SeamIsotropy.snocVec_init
#print axioms SeamIsotropy.snocVec_last
#print axioms SeamIsotropy.snocVec_vxor
#print axioms SeamIsotropy.sylvester_rank_ineq
#print axioms SeamIsotropy.sympInner
#print axioms SeamIsotropy.sympInner_comm
#print axioms SeamIsotropy.sympInner_vxor_left
#print axioms SeamIsotropy.sympInner_vxor_right
#print axioms SeamIsotropy.sympInner_zero_left
#print axioms SeamIsotropy.sympInner_zero_right
#print axioms SeamIsotropy.sympJ
#print axioms SeamIsotropy.sympJ_diag
#print axioms SeamIsotropy.sympJ_symm
#print axioms SeamIsotropy.theorem4B_case_B1
#print axioms SeamIsotropy.theorem4B_case_B2_phase_law
#print axioms SeamIsotropy.theorem4_commuting_pointwise
#print axioms SeamIsotropy.vstackMat
#print axioms SeamIsotropy.wireRankTrace
#print axioms SeamIsotropy.wireRankTrace_sound
#print axioms SeamIsotropy.wireStepRank
#print axioms SeamIsotropy.wire_rank_monotone_aux
#print axioms SeamIsotropy.wire_rank_step
#print axioms SeamIsotropy.zeroOffWire
#print axioms SeamIsotropy.zeroOffWire_true_iff

-- SeamIsotropy.OP4Witnesses (17 theorems, 56 defs/types)
#print axioms SeamIsotropy.OP4Witnesses.AncGate
#print axioms SeamIsotropy.OP4Witnesses.AncGate.ctorElim
#print axioms SeamIsotropy.OP4Witnesses.AncGate.ctorElimType
#print axioms SeamIsotropy.OP4Witnesses.AncGate.czSysAnc
#print axioms SeamIsotropy.OP4Witnesses.AncGate.hAnc
#print axioms SeamIsotropy.OP4Witnesses.AncGate.parityP8
#print axioms SeamIsotropy.OP4Witnesses.State2Anc
#print axioms SeamIsotropy.OP4Witnesses.blk_ccz
#print axioms SeamIsotropy.OP4Witnesses.c1_ccz
#print axioms SeamIsotropy.OP4Witnesses.cczPhase
#print axioms SeamIsotropy.OP4Witnesses.csCsPhase
#print axioms SeamIsotropy.OP4Witnesses.doubleCCZPhase
#print axioms SeamIsotropy.OP4Witnesses.evalCircuit1Anc
#print axioms SeamIsotropy.OP4Witnesses.evalCircuit2Anc
#print axioms SeamIsotropy.OP4Witnesses.evalSignedPhase6
#print axioms SeamIsotropy.OP4Witnesses.fullMomentBit6
#print axioms SeamIsotropy.OP4Witnesses.fullMomentRadTrivial6
#print axioms SeamIsotropy.OP4Witnesses.gateHCount
#print axioms SeamIsotropy.OP4Witnesses.gateTCount
#print axioms SeamIsotropy.OP4Witnesses.hCount
#print axioms SeamIsotropy.OP4Witnesses.instDecidableEqAncGate
#print axioms SeamIsotropy.OP4Witnesses.instDecidableEqAncGate.decEq
#print axioms SeamIsotropy.OP4Witnesses.instReprAncGate
#print axioms SeamIsotropy.OP4Witnesses.instReprAncGate.repr
#print axioms SeamIsotropy.OP4Witnesses.isC3Mobius6
#print axioms SeamIsotropy.OP4Witnesses.maskParity6
#print axioms SeamIsotropy.OP4Witnesses.mobius6
#print axioms SeamIsotropy.OP4Witnesses.mobiusPass6
#print axioms SeamIsotropy.OP4Witnesses.popcount6
#print axioms SeamIsotropy.OP4Witnesses.quadMat6
#print axioms SeamIsotropy.OP4Witnesses.s43_block_c_pf0
#print axioms SeamIsotropy.OP4Witnesses.s43_block_c_pf1
#print axioms SeamIsotropy.OP4Witnesses.s43_block_g
#print axioms SeamIsotropy.OP4Witnesses.s43_out_pf0
#print axioms SeamIsotropy.OP4Witnesses.s43_out_pf1
#print axioms SeamIsotropy.OP4Witnesses.stepGate1Anc
#print axioms SeamIsotropy.OP4Witnesses.stepGate2Anc
#print axioms SeamIsotropy.OP4Witnesses.tCount
#print axioms SeamIsotropy.OP4Witnesses.testBit
#print axioms SeamIsotropy.OP4Witnesses.witnessA_c2
#print axioms SeamIsotropy.OP4Witnesses.witnessA_c4
#print axioms SeamIsotropy.OP4Witnesses.witnessA_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessA_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessA_exact_unitary
#print axioms SeamIsotropy.OP4Witnesses.witnessB_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessB_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessB_exact_unitary
#print axioms SeamIsotropy.OP4Witnesses.witnessC_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessC_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessC_exact_unitary
#print axioms SeamIsotropy.OP4Witnesses.witnessD_c2
#print axioms SeamIsotropy.OP4Witnesses.witnessD_c3
#print axioms SeamIsotropy.OP4Witnesses.witnessD_c4
#print axioms SeamIsotropy.OP4Witnesses.witnessD_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessD_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessD_exact_unitary
#print axioms SeamIsotropy.OP4Witnesses.witnessEFGH_c3_nu6_ranks
#print axioms SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_clean_action
#print axioms SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessE_phase
#print axioms SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_clean_action
#print axioms SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessF_phase
#print axioms SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_clean_action
#print axioms SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessG_phase
#print axioms SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_circuit
#print axioms SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_clean_action
#print axioms SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_counts
#print axioms SeamIsotropy.OP4Witnesses.witnessH_phase

-- Fail-closed environment-wide Lean.collectAxioms sweep + dynamic public count cross-check
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound]
  let isAux (n : Name) : Bool :=
    if n.isInternal then true
    else
      let s := n.toString
      let parts := s.splitOn "."
      let last := parts.getLast!
      let auxSuffixes : List String := [
        "rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow",
        "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "elim",
        "sizeOf_spec", "eq_def", "induct", "fun_cases", "inj", "injEq"
      ]
      let auxPrefixes : List String := [
        "match_", "proof_", "_private", "_unsafe_rec", "_cstage", "_closed",
        "_boxed", "_redArg", "eq_"
      ]
      auxSuffixes.contains last ||
      auxPrefixes.any (fun p => last.startsWith p) ||
      parts.any (fun part => part == "_private" || part.startsWith "match_" || part.startsWith "proof_")
  let listedPublic : List Name := [
    `SeamIsotropy.Mat,
    `SeamIsotropy.Vec,
    `SeamIsotropy.beqFin,
    `SeamIsotropy.beqFin_comm,
    `SeamIsotropy.beqFin_false_iff,
    `SeamIsotropy.beqFin_self,
    `SeamIsotropy.beqFin_true_iff,
    `SeamIsotropy.countFin,
    `SeamIsotropy.countFin_congr,
    `SeamIsotropy.countFin_delta,
    `SeamIsotropy.countFin_false,
    `SeamIsotropy.countFin_le,
    `SeamIsotropy.countFin_le_n,
    `SeamIsotropy.countFin_or_le,
    `SeamIsotropy.countFin_true,
    `SeamIsotropy.findFin,
    `SeamIsotropy.findFin_none,
    `SeamIsotropy.findFin_some,
    `SeamIsotropy.unitVec,
    `SeamIsotropy.vand,
    `SeamIsotropy.vbeq,
    `SeamIsotropy.vbeq_false_iff,
    `SeamIsotropy.vbeq_true_iff,
    `SeamIsotropy.vdot,
    `SeamIsotropy.vdot_comm,
    `SeamIsotropy.vdot_one_left,
    `SeamIsotropy.vdot_self,
    `SeamIsotropy.vdot_vxor_left,
    `SeamIsotropy.vdot_vxor_right,
    `SeamIsotropy.vone,
    `SeamIsotropy.vtriple,
    `SeamIsotropy.vtriple_eq_vdot_vand,
    `SeamIsotropy.vtriple_one_left,
    `SeamIsotropy.vtriple_symm_12,
    `SeamIsotropy.vtriple_symm_23,
    `SeamIsotropy.vtriple_vxor_left,
    `SeamIsotropy.vweight,
    `SeamIsotropy.vweight_vand_add_vxor,
    `SeamIsotropy.vxor,
    `SeamIsotropy.vxor_assoc,
    `SeamIsotropy.vxor_comm,
    `SeamIsotropy.vxor_self,
    `SeamIsotropy.vxor_zero_left,
    `SeamIsotropy.vxor_zero_right,
    `SeamIsotropy.vzero,
    `SeamIsotropy.xorFin,
    `SeamIsotropy.xorFin_and_left,
    `SeamIsotropy.xorFin_and_right,
    `SeamIsotropy.xorFin_congr,
    `SeamIsotropy.xorFin_delta_left,
    `SeamIsotropy.xorFin_delta_right,
    `SeamIsotropy.xorFin_eq_countFin_mod2,
    `SeamIsotropy.xorFin_false,
    `SeamIsotropy.xorFin_swap,
    `SeamIsotropy.xorFin_xor,
    `SeamIsotropy.Alt3Form,
    `SeamIsotropy.Alt3Form.alt12,
    `SeamIsotropy.Alt3Form.eval,
    `SeamIsotropy.Alt3Form.mk,
    `SeamIsotropy.Alt3Form.sym12,
    `SeamIsotropy.Alt3Form.sym23,
    `SeamIsotropy.IsNonClifford,
    `SeamIsotropy.IsPureCubicList,
    `SeamIsotropy.RepresentsMoments,
    `SeamIsotropy.RepresentsPureCubic,
    `SeamIsotropy.dropZero,
    `SeamIsotropy.dropZero_cons_zero_length,
    `SeamIsotropy.dropZero_length_le,
    `SeamIsotropy.even_pure_cubic_shrink,
    `SeamIsotropy.min_pure_cubic_length_odd,
    `SeamIsotropy.moment1,
    `SeamIsotropy.moment1_append,
    `SeamIsotropy.moment1_dropZero,
    `SeamIsotropy.moment1_shift,
    `SeamIsotropy.moment2,
    `SeamIsotropy.moment2_append,
    `SeamIsotropy.moment2_diag,
    `SeamIsotropy.moment2_dropZero,
    `SeamIsotropy.moment2_shift,
    `SeamIsotropy.moment3,
    `SeamIsotropy.moment3_append,
    `SeamIsotropy.moment3_diag_12,
    `SeamIsotropy.moment3_dropZero,
    `SeamIsotropy.moment3_shift,
    `SeamIsotropy.non_clifford_nonempty,
    `SeamIsotropy.oddBool,
    `SeamIsotropy.oddBool_even,
    `SeamIsotropy.oddBool_succ,
    `SeamIsotropy.oddBool_zero,
    `SeamIsotropy.shiftList,
    `SeamIsotropy.shiftList_length,
    `SeamIsotropy.shift_preserves_pure_cubic_even,
    `SeamIsotropy.shrinkEvenPureCubic,
    `SeamIsotropy.KernelCert,
    `SeamIsotropy.KernelCert.basis,
    `SeamIsotropy.KernelCert.basis_free_diag,
    `SeamIsotropy.KernelCert.basis_support_pivot,
    `SeamIsotropy.KernelCert.coord,
    `SeamIsotropy.KernelCert.coord_def,
    `SeamIsotropy.KernelCert.coord_left_inverse,
    `SeamIsotropy.KernelCert.free,
    `SeamIsotropy.KernelCert.freeCols,
    `SeamIsotropy.KernelCert.freeCols_inj,
    `SeamIsotropy.KernelCert.freeCols_not_pivot,
    `SeamIsotropy.KernelCert.isPivot,
    `SeamIsotropy.KernelCert.kernel_complete,
    `SeamIsotropy.KernelCert.kernel_sound,
    `SeamIsotropy.KernelCert.mk,
    `SeamIsotropy.KernelCert.pivot_count,
    `SeamIsotropy.KernelCert.rank,
    `SeamIsotropy.KernelCert.rank_le_rows,
    `SeamIsotropy.KernelCert.size_eq,
    `SeamIsotropy.countFin_clear_true,
    `SeamIsotropy.countFin_ge_of_inj,
    `SeamIsotropy.countFin_set_true,
    `SeamIsotropy.extendKernelCert,
    `SeamIsotropy.idMat,
    `SeamIsotropy.kernelCertZero,
    `SeamIsotropy.matMulRect,
    `SeamIsotropy.matMulRect_assoc,
    `SeamIsotropy.matMulRect_id_left,
    `SeamIsotropy.matMulRect_id_right,
    `SeamIsotropy.matMulRect_vec,
    `SeamIsotropy.matNullity,
    `SeamIsotropy.matRank,
    `SeamIsotropy.matRank_le_cols,
    `SeamIsotropy.matRank_le_rows,
    `SeamIsotropy.matRank_mul_le_right,
    `SeamIsotropy.matRank_trans,
    `SeamIsotropy.matRank_trans_le,
    `SeamIsotropy.matTrans,
    `SeamIsotropy.matVecMul,
    `SeamIsotropy.matVecMul_id,
    `SeamIsotropy.matVecMul_vxor,
    `SeamIsotropy.matVecMul_zero,
    `SeamIsotropy.rank_le_of_kernel_sub,
    `SeamIsotropy.rank_nullity_rect,
    `SeamIsotropy.rref_kernel_basis,
    `SeamIsotropy.skipFin,
    `SeamIsotropy.skipFin_inj,
    `SeamIsotropy.skipFin_ne,
    `SeamIsotropy.xorFin_skip,
    `SeamIsotropy.zeroMat,
    `SeamIsotropy.Alt3Form.evalLin,
    `SeamIsotropy.HasMinDualDistGe4,
    `SeamIsotropy.IsNonDegenerate,
    `SeamIsotropy.IsReducedParityList,
    `SeamIsotropy.IsSelfOrthogonal,
    `SeamIsotropy.SelfDualCode,
    `SeamIsotropy.SelfDualCode.G,
    `SeamIsotropy.SelfDualCode.HasMinDistGe4,
    `SeamIsotropy.SelfDualCode.full_rank,
    `SeamIsotropy.SelfDualCode.mk,
    `SeamIsotropy.SelfDualCode.self_orth,
    `SeamIsotropy.all_ones_in_radical,
    `SeamIsotropy.appendRow,
    `SeamIsotropy.blockDiagMat,
    `SeamIsotropy.canonical_quotient_puncture_independent,
    `SeamIsotropy.codeForm,
    `SeamIsotropy.codeForm_shift_c1,
    `SeamIsotropy.coeffInRowSpan,
    `SeamIsotropy.coeffInRowSpan_sound,
    `SeamIsotropy.decomposable_has_radical,
    `SeamIsotropy.evalLin_from_parity_list,
    `SeamIsotropy.exists_nonzero_ker,
    `SeamIsotropy.exists_skipFin_eq,
    `SeamIsotropy.extend_self_orth_multi,
    `SeamIsotropy.extend_self_orth_step,
    `SeamIsotropy.in_rowSpan_of_rank_eq,
    `SeamIsotropy.ker_appendRow_sub,
    `SeamIsotropy.kernel_trivial_of_nullity_zero,
    `SeamIsotropy.listToMat,
    `SeamIsotropy.matRank_le_appendRow,
    `SeamIsotropy.matToList,
    `SeamIsotropy.matToList_get,
    `SeamIsotropy.matToList_length,
    `SeamIsotropy.minimal_parity_list_is_reduced,
    `SeamIsotropy.moment1_eq_xorFin_listToMat,
    `SeamIsotropy.moment1_matToList,
    `SeamIsotropy.moment1_removeAt,
    `SeamIsotropy.moment2_eq_xorFin_listToMat,
    `SeamIsotropy.moment2_matToList,
    `SeamIsotropy.moment2_removeAt,
    `SeamIsotropy.moment3_eq_xorFin_listToMat,
    `SeamIsotropy.moment3_matToList,
    `SeamIsotropy.moment3_removeAt,
    `SeamIsotropy.nondegenerate_full_col_rank,
    `SeamIsotropy.op5_tight_iff_self_dual_d4,
    `SeamIsotropy.parity_set_to_self_dual_embedding,
    `SeamIsotropy.punctureVec,
    `SeamIsotropy.removeAt,
    `SeamIsotropy.removeAt_get_lt,
    `SeamIsotropy.removeAt_length,
    `SeamIsotropy.rowCombo,
    `SeamIsotropy.rowCombo_unit,
    `SeamIsotropy.rowCombo_vxor,
    `SeamIsotropy.rowCombo_zero,
    `SeamIsotropy.self_dual_contains_vone,
    `SeamIsotropy.self_dual_min_dist_codeword,
    `SeamIsotropy.self_dual_rowCombo_inj,
    `SeamIsotropy.self_dual_rowSpan_eq_ker,
    `SeamIsotropy.self_dual_subspace_to_parity_set,
    `SeamIsotropy.self_orth_ker,
    `SeamIsotropy.self_orth_rowCombo,
    `SeamIsotropy.self_orth_vone_in_ker,
    `SeamIsotropy.solve_rect_full_rank,
    `SeamIsotropy.universal_d4_of_minimal_tight,
    `SeamIsotropy.vdot_rowCombo_left,
    `SeamIsotropy.vdot_vxor_two_units,
    `SeamIsotropy.vweight_two_indices,
    `SeamIsotropy.vweight_vxor_two_units,
    `SeamIsotropy.xorFin_cast,
    `SeamIsotropy.xorFin_cons,
    `SeamIsotropy.xorFin_eq_zero_of_len_zero,
    `SeamIsotropy.xorFin_support_two,
    `SeamIsotropy.InCubicRadical,
    `SeamIsotropy.LineCert,
    `SeamIsotropy.LineCert.len_eq,
    `SeamIsotropy.LineCert.mk,
    `SeamIsotropy.LineCert.parities,
    `SeamIsotropy.LineCert.parities_len,
    `SeamIsotropy.LineCert.rep,
    `SeamIsotropy.LineCert.tailRest,
    `SeamIsotropy.buildLineCert,
    `SeamIsotropy.ccz7,
    `SeamIsotropy.det3Bool,
    `SeamIsotropy.embed2,
    `SeamIsotropy.embed2List,
    `SeamIsotropy.embed2List_length,
    `SeamIsotropy.isConsecTriple,
    `SeamIsotropy.isConsecTriple_alt12,
    `SeamIsotropy.isConsecTriple_shift2,
    `SeamIsotropy.isConsecTriple_sym12,
    `SeamIsotropy.isConsecTriple_sym23,
    `SeamIsotropy.isConsecTriple_true_iff,
    `SeamIsotropy.lineCert3,
    `SeamIsotropy.lineCert6,
    `SeamIsotropy.lineCubic,
    `SeamIsotropy.lineCubic_radical_zero,
    `SeamIsotropy.line_cubic_tight_all_n,
    `SeamIsotropy.moment1_ccz7,
    `SeamIsotropy.moment1_embed2List,
    `SeamIsotropy.moment2_ccz7,
    `SeamIsotropy.moment2_embed2List,
    `SeamIsotropy.moment3_ccz7,
    `SeamIsotropy.moment3_embed2List,
    `SeamIsotropy.stepLineCert,
    `SeamIsotropy.DivisionAlg,
    `SeamIsotropy.DivisionAlg.mk,
    `SeamIsotropy.DivisionAlg.mul,
    `SeamIsotropy.DivisionAlg.mul_assoc,
    `SeamIsotropy.DivisionAlg.mul_comm,
    `SeamIsotropy.DivisionAlg.mul_xor_left,
    `SeamIsotropy.DivisionAlg.mul_xor_right,
    `SeamIsotropy.DivisionAlg.mul_zero_left,
    `SeamIsotropy.DivisionAlg.mul_zero_right,
    `SeamIsotropy.DivisionAlg.no_zero_div,
    `SeamIsotropy.DivisionAlg.tr,
    `SeamIsotropy.DivisionAlg.tr_mul_zero_iff,
    `SeamIsotropy.DivisionAlg.tr_nondeg,
    `SeamIsotropy.DivisionAlg.tr_xor,
    `SeamIsotropy.DivisionAlg.tr_zero,
    `SeamIsotropy.activeList,
    `SeamIsotropy.activeList_length,
    `SeamIsotropy.activeList_true,
    `SeamIsotropy.activeList_true_nat,
    `SeamIsotropy.block0,
    `SeamIsotropy.block1,
    `SeamIsotropy.block2,
    `SeamIsotropy.ceilDiv2,
    `SeamIsotropy.ceilLog2,
    `SeamIsotropy.ceilLog2Aux,
    `SeamIsotropy.ceilLog2Aux_le,
    `SeamIsotropy.ceilLog2Aux_pow,
    `SeamIsotropy.ceilLog2_le_of_pow,
    `SeamIsotropy.ceilLog2_pos,
    `SeamIsotropy.ceilLog2_pow,
    `SeamIsotropy.codeContractMat,
    `SeamIsotropy.code_krawtchouk_k1_zero,
    `SeamIsotropy.contractMat,
    `SeamIsotropy.contractMat_fieldTrace_vec,
    `SeamIsotropy.contractMat_from_parity_list,
    `SeamIsotropy.countFin_activeList,
    `SeamIsotropy.countVecBool,
    `SeamIsotropy.countVecBool_add_not,
    `SeamIsotropy.countVecBool_congr,
    `SeamIsotropy.countVecBool_false,
    `SeamIsotropy.countVecBool_true,
    `SeamIsotropy.countVecBool_xor_shift,
    `SeamIsotropy.existsVec,
    `SeamIsotropy.existsVec_none,
    `SeamIsotropy.existsVec_some,
    `SeamIsotropy.exists_min_weight_codeword,
    `SeamIsotropy.fieldTraceCubic,
    `SeamIsotropy.fieldTraceCubic_defect_lower_bound,
    `SeamIsotropy.fieldTraceCubic_rank_ge_2k,
    `SeamIsotropy.fieldTraceEval,
    `SeamIsotropy.fieldTraceLin,
    `SeamIsotropy.fieldTraceLin_sym13,
    `SeamIsotropy.fieldTraceLin_xor_left,
    `SeamIsotropy.fieldTraceLin_zero_left,
    `SeamIsotropy.floorDiv2Sum,
    `SeamIsotropy.floorDiv2Sum_exact_popCount,
    `SeamIsotropy.floorDiv2Sum_zero,
    `SeamIsotropy.gf4Alg,
    `SeamIsotropy.gf4_defect_lower_bound,
    `SeamIsotropy.griesmerSum,
    `SeamIsotropy.griesmerSum_exact_popCount,
    `SeamIsotropy.griesmerSum_ge_len,
    `SeamIsotropy.griesmerSum_ge_two_mul_sub_two,
    `SeamIsotropy.griesmerSum_mono,
    `SeamIsotropy.griesmerSum_split,
    `SeamIsotropy.griesmerSum_succ_eq_floorDiv2Sum,
    `SeamIsotropy.griesmerSum_zero_d,
    `SeamIsotropy.griesmer_bound_f2,
    `SeamIsotropy.linear_vec_expand,
    `SeamIsotropy.macwilliams_n6_a4_eq_10,
    `SeamIsotropy.macwilliams_n6_a4_ge_10,
    `SeamIsotropy.macwilliams_n7_a4_ge_9,
    `SeamIsotropy.mod4_parity_dichotomy,
    `SeamIsotropy.nat_le_two_pow,
    `SeamIsotropy.popCountAux,
    `SeamIsotropy.popCountAux_extra_fuel,
    `SeamIsotropy.popCountAux_ge,
    `SeamIsotropy.popCountNat,
    `SeamIsotropy.popCountNat_le,
    `SeamIsotropy.popCountNat_succ,
    `SeamIsotropy.popCountNat_two_mul_add_one,
    `SeamIsotropy.popCountNat_zero,
    `SeamIsotropy.rank_lt_of_strict_kernel_sub,
    `SeamIsotropy.self_dual_contract_rank_formula,
    `SeamIsotropy.self_dual_contract_rank_saturation,
    `SeamIsotropy.subcodeSuppMat,
    `SeamIsotropy.sumVecInt,
    `SeamIsotropy.sumVecInt_add,
    `SeamIsotropy.sumVecInt_char_nonzero,
    `SeamIsotropy.sumVecInt_char_zero,
    `SeamIsotropy.sumVecInt_congr,
    `SeamIsotropy.two_k_add_1_lt_pow_3k,
    `SeamIsotropy.two_k_add_2_le_pow_k_add_1,
    `SeamIsotropy.uniform_rank_2k_defect,
    `SeamIsotropy.uniform_rank_2k_defect_exact,
    `SeamIsotropy.vcons,
    `SeamIsotropy.vweight_add_vxor_split,
    `SeamIsotropy.vweight_vxor_mod4_of_orth,
    `SeamIsotropy.wt_ge_rank_add_two,
    `SeamIsotropy.wt_ge_rank_add_two_of_nonzero,
    `SeamIsotropy.xorFin_activeList,
    `SeamIsotropy.IsIsotropic2,
    `SeamIsotropy.IsIsotropic3,
    `SeamIsotropy.IsTriorthogonalCode,
    `SeamIsotropy.imgCode,
    `SeamIsotropy.iso2_iff_schur_sq_in_Cp,
    `SeamIsotropy.iso2_iff_schur_sq_in_dual,
    `SeamIsotropy.iso3_iff_triorthogonal,
    `SeamIsotropy.pure_cubic_colCode_self_orth,
    `SeamIsotropy.rowCombo_imgCode,
    `SeamIsotropy.wt4_disjoint_in_2iso,
    `SeamIsotropy.G24Code,
    `SeamIsotropy.G24_gens,
    `SeamIsotropy.addHist,
    `SeamIsotropy.allFin,
    `SeamIsotropy.allFin_true_iff,
    `SeamIsotropy.bitOf,
    `SeamIsotropy.cert_golay_G24_dmin_ge_8,
    `SeamIsotropy.cert_golay_G24_puncture_match,
    `SeamIsotropy.cert_golay_g22_dmin_ge_6,
    `SeamIsotropy.cert_golay_g22_puncture_match,
    `SeamIsotropy.cert_n10_golay_g22_parity_set,
    `SeamIsotropy.cert_n11_golay_G24_parity_set,
    `SeamIsotropy.cert_n6_D2,
    `SeamIsotropy.cert_n6_GF4,
    `SeamIsotropy.cert_n6_tri,
    `SeamIsotropy.cert_n7_D2_ext2,
    `SeamIsotropy.cert_n7_Fano,
    `SeamIsotropy.cert_n7_G2_octonion,
    `SeamIsotropy.cert_n7_GF4_ext,
    `SeamIsotropy.cert_n7_factor_sp6,
    `SeamIsotropy.cert_n7_line,
    `SeamIsotropy.cert_n8_h18,
    `SeamIsotropy.cert_n8_i18_1,
    `SeamIsotropy.cert_n9_D3,
    `SeamIsotropy.cert_n9_c20_3,
    `SeamIsotropy.cert_n9_c20_4,
    `SeamIsotropy.cert_n9_d20_plus,
    `SeamIsotropy.cert_n9_j20,
    `SeamIsotropy.cert_n9_line,
    `SeamIsotropy.checkPunctureMatch,
    `SeamIsotropy.checkPureCubicMask,
    `SeamIsotropy.checkReducedMask,
    `SeamIsotropy.checkRepMask,
    `SeamIsotropy.checkRowsDiv4,
    `SeamIsotropy.checkSelfOrthGens,
    `SeamIsotropy.checkSysIdent,
    `SeamIsotropy.checkSysWeights123,
    `SeamIsotropy.contractMat_W_cross_ext,
    `SeamIsotropy.contractMat_f8,
    `SeamIsotropy.edgesToAlt3,
    `SeamIsotropy.edges_n6_D2,
    `SeamIsotropy.edges_n6_GF4,
    `SeamIsotropy.edges_n6_tri,
    `SeamIsotropy.edges_n7_D2ext2,
    `SeamIsotropy.edges_n7_Fano,
    `SeamIsotropy.edges_n7_G2,
    `SeamIsotropy.edges_n7_GF4ext,
    `SeamIsotropy.edges_n7_factor,
    `SeamIsotropy.edges_n7_line,
    `SeamIsotropy.edges_n8_W_cross_ext,
    `SeamIsotropy.edges_n8_h18,
    `SeamIsotropy.edges_n8_i18_1,
    `SeamIsotropy.edges_n9_D3,
    `SeamIsotropy.edges_n9_c20_3,
    `SeamIsotropy.edges_n9_c20_4,
    `SeamIsotropy.edges_n9_d20p,
    `SeamIsotropy.edges_n9_j20,
    `SeamIsotropy.edges_n9_line,
    `SeamIsotropy.g22Code,
    `SeamIsotropy.g22_gens,
    `SeamIsotropy.gensToMat,
    `SeamIsotropy.histOfRank,
    `SeamIsotropy.isPureCubic_of_checkMask,
    `SeamIsotropy.isReduced_of_checkMask,
    `SeamIsotropy.isSelfOrth_of_checkGens,
    `SeamIsotropy.isSysIdent_of_check,
    `SeamIsotropy.listRowRankAux,
    `SeamIsotropy.maskListToVecList,
    `SeamIsotropy.maskListToVecList_get,
    `SeamIsotropy.maskListToVecList_length,
    `SeamIsotropy.maskToVec,
    `SeamIsotropy.maskToVec_eq_iff_mod,
    `SeamIsotropy.mask_n10_g22,
    `SeamIsotropy.mask_n11_G24,
    `SeamIsotropy.mask_n6_D2,
    `SeamIsotropy.mask_n6_GF4,
    `SeamIsotropy.mask_n6_tri,
    `SeamIsotropy.mask_n7_D2ext2,
    `SeamIsotropy.mask_n7_Fano,
    `SeamIsotropy.mask_n7_G2,
    `SeamIsotropy.mask_n7_GF4ext,
    `SeamIsotropy.mask_n7_factor,
    `SeamIsotropy.mask_n7_line,
    `SeamIsotropy.mask_n8_h18,
    `SeamIsotropy.mask_n8_i18_1,
    `SeamIsotropy.mask_n9_D3,
    `SeamIsotropy.mask_n9_c20_3,
    `SeamIsotropy.mask_n9_c20_4,
    `SeamIsotropy.mask_n9_d20p,
    `SeamIsotropy.mask_n9_j20,
    `SeamIsotropy.mask_n9_line,
    `SeamIsotropy.memTriple,
    `SeamIsotropy.moment1Mask,
    `SeamIsotropy.moment1_maskList,
    `SeamIsotropy.moment2Mask,
    `SeamIsotropy.moment2_maskList,
    `SeamIsotropy.moment2_sym12,
    `SeamIsotropy.moment3Mask,
    `SeamIsotropy.moment3_maskList,
    `SeamIsotropy.moment3_sym12,
    `SeamIsotropy.moment3_sym23,
    `SeamIsotropy.n8_f8_and_W_cross_ext_same_rank_hist,
    `SeamIsotropy.nat_beq_comm,
    `SeamIsotropy.popWeightMask,
    `SeamIsotropy.punctureMatch_of_check,
    `SeamIsotropy.rankHistBool8,
    `SeamIsotropy.representsPureCubic_of_checkMask,
    `SeamIsotropy.rows_div4_of_check,
    `SeamIsotropy.sort3,
    `SeamIsotropy.sort3_sym12,
    `SeamIsotropy.sort3_sym23,
    `SeamIsotropy.sysIdent_full_rank,
    `SeamIsotropy.sys_doubly_even_dmin_ge_8,
    `SeamIsotropy.sys_self_dual_dmin_ge_6,
    `SeamIsotropy.sys_weights_of_check,
    `SeamIsotropy.vdotMask,
    `SeamIsotropy.vweight_one_eq_unit,
    `SeamIsotropy.vweight_three_decomp,
    `SeamIsotropy.xorFin_eq_moment3Mask,
    `SeamIsotropy.xorRows,
    `SeamIsotropy.Z8,
    `SeamIsotropy.Z8.a0,
    `SeamIsotropy.Z8.a1,
    `SeamIsotropy.Z8.a2,
    `SeamIsotropy.Z8.a3,
    `SeamIsotropy.Z8.add,
    `SeamIsotropy.Z8.add_assoc,
    `SeamIsotropy.Z8.add_comm,
    `SeamIsotropy.Z8.add_mul,
    `SeamIsotropy.Z8.add_neg_self,
    `SeamIsotropy.Z8.add_zero,
    `SeamIsotropy.Z8.classify_h2,
    `SeamIsotropy.Z8.classify_h3,
    `SeamIsotropy.Z8.classify_h4,
    `SeamIsotropy.Z8.classify_h4_opt,
    `SeamIsotropy.Z8.conj,
    `SeamIsotropy.Z8.countFin8,
    `SeamIsotropy.Z8.countH4ByParity,
    `SeamIsotropy.Z8.decode4Omega,
    `SeamIsotropy.Z8.decode4Omega_eq_some_iff,
    `SeamIsotropy.Z8.decodeBasis4,
    `SeamIsotropy.Z8.decodeBasis4_eq_some_iff,
    `SeamIsotropy.Z8.evalH2,
    `SeamIsotropy.Z8.evalH3,
    `SeamIsotropy.Z8.evalH4,
    `SeamIsotropy.Z8.even_line_unit_sum_rigidity,
    `SeamIsotropy.Z8.h4SpecOpt,
    `SeamIsotropy.Z8.h4_case2_angle_law,
    `SeamIsotropy.Z8.h4_parity_counts,
    `SeamIsotropy.Z8.isValidH4Spec,
    `SeamIsotropy.Z8.mk,
    `SeamIsotropy.Z8.mk_eq,
    `SeamIsotropy.Z8.mul,
    `SeamIsotropy.Z8.mulOmega,
    `SeamIsotropy.Z8.mulOmega_eq_mul,
    `SeamIsotropy.Z8.mul_add,
    `SeamIsotropy.Z8.mul_assoc,
    `SeamIsotropy.Z8.mul_comm,
    `SeamIsotropy.Z8.mul_ofInt4_omegaPow_ne_zero,
    `SeamIsotropy.Z8.mul_omegaPow_cancel,
    `SeamIsotropy.Z8.mul_omegaPow_cancel_rev,
    `SeamIsotropy.Z8.mul_omegaPow_sumOmega,
    `SeamIsotropy.Z8.mul_one,
    `SeamIsotropy.Z8.mul_scaleInt_sqrt2_omegaPow,
    `SeamIsotropy.Z8.mul_zero,
    `SeamIsotropy.Z8.neg,
    `SeamIsotropy.Z8.normSq,
    `SeamIsotropy.Z8.odd_line_all_17,
    `SeamIsotropy.Z8.odd_line_unit_sum_rigidity,
    `SeamIsotropy.Z8.ofInt,
    `SeamIsotropy.Z8.omega,
    `SeamIsotropy.Z8.omegaPow,
    `SeamIsotropy.Z8.omegaPow_a0_eq_one_iff,
    `SeamIsotropy.Z8.omegaPow_a0_le_one,
    `SeamIsotropy.Z8.omegaPow_add,
    `SeamIsotropy.Z8.omegaPow_conj,
    `SeamIsotropy.Z8.omegaPow_inv_mul,
    `SeamIsotropy.Z8.omegaPow_mul_inv,
    `SeamIsotropy.Z8.omegaPow_normSq,
    `SeamIsotropy.Z8.omega_pow4,
    `SeamIsotropy.Z8.one,
    `SeamIsotropy.Z8.one_mul,
    `SeamIsotropy.Z8.pi_mul_cofactor,
    `SeamIsotropy.Z8.projSqrt2,
    `SeamIsotropy.Z8.projSqrt2_add,
    `SeamIsotropy.Z8.projSqrt2_omegaPow_eq_one_iff,
    `SeamIsotropy.Z8.projSqrt2_omegaPow_le_one,
    `SeamIsotropy.Z8.projSqrt2_sumOmega_le_len,
    `SeamIsotropy.Z8.scaleInt,
    `SeamIsotropy.Z8.scaleInt_eq_mul_ofInt,
    `SeamIsotropy.Z8.scaleInt_mul_omegaPow,
    `SeamIsotropy.Z8.sqrt2,
    `SeamIsotropy.Z8.sqrt2_sq,
    `SeamIsotropy.Z8.stepH,
    `SeamIsotropy.Z8.stepZ,
    `SeamIsotropy.Z8.sub,
    `SeamIsotropy.Z8.sumOmega,
    `SeamIsotropy.Z8.sumOmega_a0_le_len,
    `SeamIsotropy.Z8.sumOmega_a1_eq_count1,
    `SeamIsotropy.Z8.sumOmega_eq_ofInt_len_iff,
    `SeamIsotropy.Z8.targetBasis,
    `SeamIsotropy.Z8.two_term_sqrt2_iff,
    `SeamIsotropy.Z8.two_term_two_iff,
    `SeamIsotropy.Z8.two_term_zero_iff,
    `SeamIsotropy.Z8.valsOfParity,
    `SeamIsotropy.Z8.zero,
    `SeamIsotropy.Z8.zero_add,
    `SeamIsotropy.Z8.zero_mul,
    `SeamIsotropy.instDecidableEqZ8,
    `SeamIsotropy.instDecidableEqZ8.decEq,
    `SeamIsotropy.instReprZ8,
    `SeamIsotropy.instReprZ8.repr,
    `SeamIsotropy.affine_xor_shift_bit,
    `SeamIsotropy.affine_xor_shift_phasePoly,
    `SeamIsotropy.base4,
    `SeamIsotropy.base4_moments,
    `SeamIsotropy.boolToInt,
    `SeamIsotropy.bucketParity,
    `SeamIsotropy.bucketParity_relations,
    `SeamIsotropy.bucketSplice,
    `SeamIsotropy.bucketSpliceRank4,
    `SeamIsotropy.bucket_parities_all_odd,
    `SeamIsotropy.bucket_splice_all_n,
    `SeamIsotropy.bucket_splice_pure_cubic_all_n,
    `SeamIsotropy.bucket_splice_rank4_all_n,
    `SeamIsotropy.classify4,
    `SeamIsotropy.coeffSum,
    `SeamIsotropy.even_nonzero_moment2_ge2,
    `SeamIsotropy.gadgetSplice,
    `SeamIsotropy.general_gadget_splice,
    `SeamIsotropy.k6Plain,
    `SeamIsotropy.k6Plain_moments,
    `SeamIsotropy.k6Sigma,
    `SeamIsotropy.k6Sigma_moments,
    `SeamIsotropy.linear_xor_shift_phasePoly,
    `SeamIsotropy.moment1_shift_even,
    `SeamIsotropy.moment2_shift_even,
    `SeamIsotropy.moment2_shift_even_m1_zero,
    `SeamIsotropy.moment3_shift_even_m1_zero,
    `SeamIsotropy.negateSignedList,
    `SeamIsotropy.negateSignedList_length,
    `SeamIsotropy.phasePoly,
    `SeamIsotropy.qPair,
    `SeamIsotropy.qPair_diag,
    `SeamIsotropy.qPair_self,
    `SeamIsotropy.qPair_symm,
    `SeamIsotropy.qRank4,
    `SeamIsotropy.qRank4_diag,
    `SeamIsotropy.qRank4_i0_i1,
    `SeamIsotropy.qRank4_symm,
    `SeamIsotropy.shiftSignedList,
    `SeamIsotropy.shiftSignedList_length,
    `SeamIsotropy.sigma4,
    `SeamIsotropy.wedge12,
    `SeamIsotropy.wedge12_congr_Q,
    `SeamIsotropy.wedge12_vxor_Q,
    `SeamIsotropy.wedge12_vxor_left,
    `SeamIsotropy.wedge12_zero_left,
    `SeamIsotropy.Distinct3,
    `SeamIsotropy.Distinct4,
    `SeamIsotropy.SymAlt2,
    `SeamIsotropy.SymAlt2.diag,
    `SeamIsotropy.SymAlt2.eval,
    `SeamIsotropy.SymAlt2.mk,
    `SeamIsotropy.SymAlt2.symm,
    `SeamIsotropy.case3GammaQ,
    `SeamIsotropy.case3GammaT,
    `SeamIsotropy.case3PairCoeff,
    `SeamIsotropy.case3Splice,
    `SeamIsotropy.case3_splice_all_n,
    `SeamIsotropy.h4_hybrid_switch_mod8_id,
    `SeamIsotropy.h4_nonconstant_affine_mod8_id,
    `SeamIsotropy.k2_deg4_cancel_cubic_all_n,
    `SeamIsotropy.k2_deg4_cancel_mod8,
    `SeamIsotropy.k3_parity_obstruction_all_n,
    `SeamIsotropy.prodDeg3,
    `SeamIsotropy.prodDeg3_sym12,
    `SeamIsotropy.prodDeg3_sym23,
    `SeamIsotropy.qDickson,
    `SeamIsotropy.qDickson_diag,
    `SeamIsotropy.qDickson_false_of_ne_block,
    `SeamIsotropy.qDickson_one,
    `SeamIsotropy.qDickson_pair_true,
    `SeamIsotropy.qDickson_symm,
    `SeamIsotropy.qDickson_two,
    `SeamIsotropy.qDickson_unique_partner,
    `SeamIsotropy.qDickson_zero,
    `SeamIsotropy.qStar,
    `SeamIsotropy.qStarDiag,
    `SeamIsotropy.quadSplitWitness,
    `SeamIsotropy.quad_product_splitting_all_n,
    `SeamIsotropy.quad_split_rank2,
    `SeamIsotropy.quad_split_rank4,
    `SeamIsotropy.quad_split_rank_ge6,
    `SeamIsotropy.rank4_support_of_wedge22_out,
    `SeamIsotropy.rank4_supported_prodDeg3_master,
    `SeamIsotropy.splitEllRank2,
    `SeamIsotropy.two_mul_xor_int,
    `SeamIsotropy.wedge12_sym12,
    `SeamIsotropy.wedge12_sym23,
    `SeamIsotropy.wedge22,
    `SeamIsotropy.HasRank,
    `SeamIsotropy.countVec,
    `SeamIsotropy.countVec_congr,
    `SeamIsotropy.countVec_false,
    `SeamIsotropy.countVec_partition,
    `SeamIsotropy.countVec_shift_inv,
    `SeamIsotropy.crossCommMat,
    `SeamIsotropy.crossCommMat_entry,
    `SeamIsotropy.findVec,
    `SeamIsotropy.findVec_none,
    `SeamIsotropy.findVec_some,
    `SeamIsotropy.h3_k1_general_joint_gram_bound,
    `SeamIsotropy.h3_k1_sharp_nu_bounds,
    `SeamIsotropy.h3_strong_op4_k0_all_n,
    `SeamIsotropy.h3_strong_op4_k1_all_n,
    `SeamIsotropy.h3_strong_op4_k1_general_moments,
    `SeamIsotropy.h3_transfer_phase_law,
    `SeamIsotropy.h4_case1_a2_zero_strong_op4,
    `SeamIsotropy.h4_case1_rank2k_sharp_nu_bound,
    `SeamIsotropy.h4_case2_k1_strong_op4,
    `SeamIsotropy.h4_case3_strong_op4,
    `SeamIsotropy.h4_k2_deg4_cancel_splice_all_n,
    `SeamIsotropy.h4_k2_joint_gram_surpluses,
    `SeamIsotropy.h4_k2_pf0_pf1_weak_op4_surpluses,
    `SeamIsotropy.hadamardWireUpdate,
    `SeamIsotropy.initVec,
    `SeamIsotropy.initVec_snoc,
    `SeamIsotropy.initWireMat,
    `SeamIsotropy.initWireMat_rank_one,
    `SeamIsotropy.joint_gram_rank_bound,
    `SeamIsotropy.kerSize,
    `SeamIsotropy.matRank_eq_cols_of_inj,
    `SeamIsotropy.matRank_eq_cols_of_left_inv,
    `SeamIsotropy.matRank_mul_le_left,
    `SeamIsotropy.matTrans_mul,
    `SeamIsotropy.matVec,
    `SeamIsotropy.matVecMul_vstackMat_zero_iff,
    `SeamIsotropy.matVec_hadamardWireUpdate,
    `SeamIsotropy.matVec_vxor,
    `SeamIsotropy.omegaPow_inj,
    `SeamIsotropy.rank_one_outer_product,
    `SeamIsotropy.rho_one_all_ranks_one,
    `SeamIsotropy.seamRank,
    `SeamIsotropy.seamRank_le_hadamard_rank,
    `SeamIsotropy.seamRank_one_hyperbolic_decomp,
    `SeamIsotropy.seamRank_symp_invariant,
    `SeamIsotropy.seamRank_zero_iff,
    `SeamIsotropy.snocVec,
    `SeamIsotropy.snocVec_init,
    `SeamIsotropy.snocVec_last,
    `SeamIsotropy.snocVec_vxor,
    `SeamIsotropy.sylvester_rank_ineq,
    `SeamIsotropy.sympInner,
    `SeamIsotropy.sympInner_comm,
    `SeamIsotropy.sympInner_vxor_left,
    `SeamIsotropy.sympInner_vxor_right,
    `SeamIsotropy.sympInner_zero_left,
    `SeamIsotropy.sympInner_zero_right,
    `SeamIsotropy.sympJ,
    `SeamIsotropy.sympJ_diag,
    `SeamIsotropy.sympJ_symm,
    `SeamIsotropy.theorem4B_case_B1,
    `SeamIsotropy.theorem4B_case_B2_phase_law,
    `SeamIsotropy.theorem4_commuting_pointwise,
    `SeamIsotropy.vstackMat,
    `SeamIsotropy.wireRankTrace,
    `SeamIsotropy.wireRankTrace_sound,
    `SeamIsotropy.wireStepRank,
    `SeamIsotropy.wire_rank_monotone_aux,
    `SeamIsotropy.wire_rank_step,
    `SeamIsotropy.zeroOffWire,
    `SeamIsotropy.zeroOffWire_true_iff,
    `SeamIsotropy.OP4Witnesses.AncGate,
    `SeamIsotropy.OP4Witnesses.AncGate.ctorElim,
    `SeamIsotropy.OP4Witnesses.AncGate.ctorElimType,
    `SeamIsotropy.OP4Witnesses.AncGate.czSysAnc,
    `SeamIsotropy.OP4Witnesses.AncGate.hAnc,
    `SeamIsotropy.OP4Witnesses.AncGate.parityP8,
    `SeamIsotropy.OP4Witnesses.State2Anc,
    `SeamIsotropy.OP4Witnesses.blk_ccz,
    `SeamIsotropy.OP4Witnesses.c1_ccz,
    `SeamIsotropy.OP4Witnesses.cczPhase,
    `SeamIsotropy.OP4Witnesses.csCsPhase,
    `SeamIsotropy.OP4Witnesses.doubleCCZPhase,
    `SeamIsotropy.OP4Witnesses.evalCircuit1Anc,
    `SeamIsotropy.OP4Witnesses.evalCircuit2Anc,
    `SeamIsotropy.OP4Witnesses.evalSignedPhase6,
    `SeamIsotropy.OP4Witnesses.fullMomentBit6,
    `SeamIsotropy.OP4Witnesses.fullMomentRadTrivial6,
    `SeamIsotropy.OP4Witnesses.gateHCount,
    `SeamIsotropy.OP4Witnesses.gateTCount,
    `SeamIsotropy.OP4Witnesses.hCount,
    `SeamIsotropy.OP4Witnesses.instDecidableEqAncGate,
    `SeamIsotropy.OP4Witnesses.instDecidableEqAncGate.decEq,
    `SeamIsotropy.OP4Witnesses.instReprAncGate,
    `SeamIsotropy.OP4Witnesses.instReprAncGate.repr,
    `SeamIsotropy.OP4Witnesses.isC3Mobius6,
    `SeamIsotropy.OP4Witnesses.maskParity6,
    `SeamIsotropy.OP4Witnesses.mobius6,
    `SeamIsotropy.OP4Witnesses.mobiusPass6,
    `SeamIsotropy.OP4Witnesses.popcount6,
    `SeamIsotropy.OP4Witnesses.quadMat6,
    `SeamIsotropy.OP4Witnesses.s43_block_c_pf0,
    `SeamIsotropy.OP4Witnesses.s43_block_c_pf1,
    `SeamIsotropy.OP4Witnesses.s43_block_g,
    `SeamIsotropy.OP4Witnesses.s43_out_pf0,
    `SeamIsotropy.OP4Witnesses.s43_out_pf1,
    `SeamIsotropy.OP4Witnesses.stepGate1Anc,
    `SeamIsotropy.OP4Witnesses.stepGate2Anc,
    `SeamIsotropy.OP4Witnesses.tCount,
    `SeamIsotropy.OP4Witnesses.testBit,
    `SeamIsotropy.OP4Witnesses.witnessA_c2,
    `SeamIsotropy.OP4Witnesses.witnessA_c4,
    `SeamIsotropy.OP4Witnesses.witnessA_circuit,
    `SeamIsotropy.OP4Witnesses.witnessA_counts,
    `SeamIsotropy.OP4Witnesses.witnessA_exact_unitary,
    `SeamIsotropy.OP4Witnesses.witnessB_circuit,
    `SeamIsotropy.OP4Witnesses.witnessB_counts,
    `SeamIsotropy.OP4Witnesses.witnessB_exact_unitary,
    `SeamIsotropy.OP4Witnesses.witnessC_circuit,
    `SeamIsotropy.OP4Witnesses.witnessC_counts,
    `SeamIsotropy.OP4Witnesses.witnessC_exact_unitary,
    `SeamIsotropy.OP4Witnesses.witnessD_c2,
    `SeamIsotropy.OP4Witnesses.witnessD_c3,
    `SeamIsotropy.OP4Witnesses.witnessD_c4,
    `SeamIsotropy.OP4Witnesses.witnessD_circuit,
    `SeamIsotropy.OP4Witnesses.witnessD_counts,
    `SeamIsotropy.OP4Witnesses.witnessD_exact_unitary,
    `SeamIsotropy.OP4Witnesses.witnessEFGH_c3_nu6_ranks,
    `SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_circuit,
    `SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_clean_action,
    `SeamIsotropy.OP4Witnesses.witnessE_pf0_gen_counts,
    `SeamIsotropy.OP4Witnesses.witnessE_phase,
    `SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_circuit,
    `SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_clean_action,
    `SeamIsotropy.OP4Witnesses.witnessF_pf0_pure_counts,
    `SeamIsotropy.OP4Witnesses.witnessF_phase,
    `SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_circuit,
    `SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_clean_action,
    `SeamIsotropy.OP4Witnesses.witnessG_pf1_gen_counts,
    `SeamIsotropy.OP4Witnesses.witnessG_phase,
    `SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_circuit,
    `SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_clean_action,
    `SeamIsotropy.OP4Witnesses.witnessH_pf1_pure_counts,
    `SeamIsotropy.OP4Witnesses.witnessH_phase
  ]
  let mut listedSet : Std.HashSet Name := {}
  for nm in listedPublic do
    if listedSet.contains nm then
      throwError s!"Duplicate declaration in listedPublic: {nm}"
    listedSet := listedSet.insert nm
  let mut total := 0
  let mut thmCount := 0
  let mut defCount := 0
  let mut envPublic : Std.HashSet Name := {}
  let mut bad : List (Name × List Name) := []
  let mut axUsed : Std.HashSet Name := {}
  let modNames := env.header.moduleNames
  for (name, cinfo) in env.constants.map₁.toList do
    if let some modIdx := env.getModuleIdxFor? name then
      let modName := modNames[modIdx.toNat]!
      if modName == `SeamIsotropy || (`SeamIsotropy).isPrefixOf modName then
        total := total + 1
        let axs := (← Lean.collectAxioms name).toList
        for a in axs do axUsed := axUsed.insert a
        let extra := axs.filter (fun a => !(allowed.contains a))
        if !extra.isEmpty then
          bad := (name, extra) :: bad
        if !isAux name then
          envPublic := envPublic.insert name
          match cinfo with
          | .thmInfo _ => thmCount := thmCount + 1
          | _ => defCount := defCount + 1
  if !bad.isEmpty then
    throwError s!"Disallowed axioms detected in {bad.length} declarations: {bad}"
  let missingFromList := envPublic.toList.filter (fun nm => !(listedSet.contains nm))
  let extraInList := listedPublic.filter (fun nm => !(envPublic.contains nm))
  if !missingFromList.isEmpty || !extraInList.isEmpty then
    throwError s!"Public declaration inventory mismatch: missing={missingFromList}, extra={extraInList}"
  let sortedAx := axUsed.toList.mergeSort (fun a b => a.toString < b.toString)
  IO.println s!"ENV_SWEEP_PASS: total_declarations={total}, public_listed={envPublic.size} ({thmCount} theorems, {defCount} defs/types), disallowed=0, axioms_used={sortedAx}"
