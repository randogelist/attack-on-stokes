# Lean 4.33 compatibility for the locked Axiom Math source files.
# Require every replaced proof line to match and leave all other lines intact.
BEGIN {
  if (file == "CollatzPosDens/Case3/C3StageNext.lean") {
    before[65] = "  ite_eq_left (Or.inl h)"
    after[65] = "  if_pos (Or.inl h)"
    before[69] = "  ite_eq_left (Or.inr le_rfl)"
    after[69] = "  if_pos (Or.inr le_rfl)"
    before[73] = "  ite_eq_right (by omega)"
    after[73] = "  if_neg (by omega)"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrZeroCutoff.lean") {
    before[49] = "  ite_eq_left hh"
    after[49] = "  if_pos hh"
    before[53] = "  ite_eq_right (not_le.mpr hh)"
    after[53] = "  if_neg (not_le.mpr hh)"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrLipConst.lean") {
    before[64] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[64] = "  if_pos ⟨h₁, h₂⟩"
    before[68] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[68] = "  if_neg h"
    before[82] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[82] = "  rw [trLipConst_of_mem (c := 4) (by decide) (by decide), show (4 : ℤ).toNat = 4 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[86] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[86] = "  rw [trLipConst_of_mem (c := 5) (by decide) (by decide), show (5 : ℤ).toNat = 5 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[90] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[90] = "  rw [trLipConst_of_mem (c := 6) (by decide) (by decide), show (6 : ℤ).toNat = 6 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[94] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[94] = "  rw [trLipConst_of_mem (c := 7) (by decide) (by decide), show (7 : ℤ).toNat = 7 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
  }
  if (file == "CollatzPosDens/FirstCrossing/FcMgf.lean") {
    before[54] = "  convert hg using 1"
    after[54] = "  convert! hg using 1"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrCapUpper.lean") {
    before[129] = "  ite_eq_left_of_eq_true _ _ (eq_true h)"
    after[129] = "  if_pos h"
    before[133] = "  ite_eq_right_of_eq_false _ _ (eq_false h.not_gt)"
    after[133] = "  if_neg h.not_gt"
    before[167] = "  ite_eq_left_of_eq_true _ _ (eq_true h)"
    after[167] = "  if_pos h"
    before[174] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[174] = "  if_neg h"
    before[205] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[205] = "  if_pos ⟨h₁, h₂⟩"
    before[210] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[210] = "  if_neg h"
  }
  if (file == "CollatzPosDens/Renewal/RnGeom4.lean") {
    before[85] = "  convert (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
    after[85] = "  convert! (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
  }
  if (file == "CollatzPosDens/Renewal/RnPascal.lean") {
    before[134] = "  convert this using 1"
    after[134] = "  convert! this using 1"
  }
  if (file == "CollatzPosDens/Mixing/MxTailStep.lean") {
    before[60] = "    convert this.mul_left (3 * (4 : ℝ)⁻¹ / x) using 1"
    after[60] = "    convert! this.mul_left (3 * (4 : ℝ)⁻¹ / x) using 1"
    before[73] = "    convert (hhs.summable.sub hgs).div_const 3 using 1"
    after[73] = "    convert! (hhs.summable.sub hgs).div_const 3 using 1"
  }
  if (file == "CollatzPosDens/Mixing/MxShLatticeSum.lean") {
    before[117] = "      convert this using 2"
    after[117] = "      rw [← sub_div, show ((i : ℝ) + 1 - c) - ((i : ℝ) - c) = 1 by ring] at this"
    before[118] = "      field_simp"
    after[118] = "      exact this"
    before[119] = "      ring"
    after[119] = ""
    before[134] = "      convert this using 2"
    after[134] = "      rw [← sub_div, show ((i : ℝ) - c) - ((i : ℝ) - 1 - c) = 1 by ring] at this"
    before[135] = "      field_simp"
    after[135] = "      exact this"
    before[136] = "      ring"
    after[136] = ""
  }
  # r3: exact source matches for the next layer of Foundation proofs.
  if (file == "CollatzPosDens/Case3/C3H17CapUp.lean") {
    before[48] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[48] = "  if_pos ⟨h₁, h₂⟩"
    before[53] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[53] = "  if_neg h"
  }
  if (file == "CollatzPosDens/Case3/C3H17Delta.lean") {
    before[47] = "/-- The aggregate range `Dʰ_s = ∑_{c=2}^{16} ϖ(c) ∑_{o=1}^{c} rg_{c,o,s}` of the phase class `s`;"
    after[47] = "attribute [-instance] Int.instConditionallyCompleteLinearOrder in\n/-- The aggregate range `Dʰ_s = ∑_{c=2}^{16} ϖ(c) ∑_{o=1}^{c} rg_{c,o,s}` of the phase class `s`;"
  }
  if (file == "CollatzPosDens/Case3/C3H17Lip.lean") {
    before[45] = "/-- The Lipschitz constants of the future costs: `𝖫_h = 0` for `h ≥ 15`, and otherwise"
    after[45] = "attribute [-instance] Int.instConditionallyCompleteLinearOrder in\n/-- The Lipschitz constants of the future costs: `𝖫_h = 0` for `h ≥ 15`, and otherwise"
    before[74] = "  rw [c3H17Lip, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),"
    after[74] = "  rw [c3H17Lip, if_neg (not_le.mpr hh),"
  }
  if (file == "CollatzPosDens/Case3/C3H17Node.lean") {
    before[52] = "/-- The rounded future costs: `cf⁺_h(z) = 1` for `h ≥ 15`, and otherwise"
    after[52] = "attribute [-instance] Int.instConditionallyCompleteLinearOrder in\n/-- The rounded future costs: `cf⁺_h(z) = 1` for `h ≥ 15`, and otherwise"
  }
  if (file == "CollatzPosDens/Case3/C3H17S.lean") {
    before[47] = "/-- The aggregate deficit `Sʰ_s = ∑_{c=2}^{16} ϖ(c) ∑_{o=1}^{c} (1 - μʰ_{c,o,s})` of the phase"
    after[47] = "attribute [-instance] Int.instConditionallyCompleteLinearOrder in\n/-- The aggregate deficit `Sʰ_s = ∑_{c=2}^{16} ϖ(c) ∑_{o=1}^{c} (1 - μʰ_{c,o,s})` of the phase"
  }
  if (file == "CollatzPosDens/Case3/C3H17Tree.lean") {
    before[270] = "    convert hsub using 1"
    after[270] = "    convert! hsub using 1"
  }
  if (file == "CollatzPosDens/Case3/C3H17ValuesDataBase.lean") {
    before[86] = "      convert hA using 2"
    after[86] = "      simpa only [mul_add, mul_one] using hA"
  }
  if (file == "CollatzPosDens/Case3/C3H17ValuesDataConst.lean") {
    before[84] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[84] = "  rw [trLipConst_of_mem (c := 3) (by decide) (by decide), show (3 : ℤ).toNat = 3 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[88] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[88] = "  rw [trLipConst_of_mem (c := 4) (by decide) (by decide), show (4 : ℤ).toNat = 4 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[92] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[92] = "  rw [trLipConst_of_mem (c := 5) (by decide) (by decide), show (5 : ℤ).toNat = 5 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[96] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[96] = "  rw [trLipConst_of_mem (c := 6) (by decide) (by decide), show (6 : ℤ).toNat = 6 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[100] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[100] = "  rw [trLipConst_of_mem (c := 7) (by decide) (by decide), show (7 : ℤ).toNat = 7 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[104] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[104] = "  rw [trLipConst_of_mem (c := 8) (by decide) (by decide), show (8 : ℤ).toNat = 8 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[108] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[108] = "  rw [trLipConst_of_mem (c := 9) (by decide) (by decide), show (9 : ℤ).toNat = 9 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[112] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[112] = "  rw [trLipConst_of_mem (c := 10) (by decide) (by decide), show (10 : ℤ).toNat = 10 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[116] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[116] = "  rw [trLipConst_of_mem (c := 11) (by decide) (by decide), show (11 : ℤ).toNat = 11 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[120] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[120] = "  rw [trLipConst_of_mem (c := 12) (by decide) (by decide), show (12 : ℤ).toNat = 12 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[124] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[124] = "  rw [trLipConst_of_mem (c := 13) (by decide) (by decide), show (13 : ℤ).toNat = 13 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[128] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[128] = "  rw [trLipConst_of_mem (c := 14) (by decide) (by decide), show (14 : ℤ).toNat = 14 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[132] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[132] = "  rw [trLipConst_of_mem (c := 15) (by decide) (by decide), show (15 : ℤ).toNat = 15 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    before[136] = "  norm_num [trLipConst, Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
    after[136] = "  rw [trLipConst_of_mem (c := 16) (by decide) (by decide), show (16 : ℤ).toNat = 16 from rfl]\n  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos]"
  }
  if (file == "CollatzPosDens/Case3/C3InitExceptionMass.lean") {
    before[352] = "      convert this using 1"
    after[352] = "      convert! this using 1"
    before[376] = "      convert this using 1"
    after[376] = "      convert! this using 1"
  }
  if (file == "CollatzPosDens/Case3/C3PascalSecondTail.lean") {
    before[56] = "    convert h using 1"
    after[56] = "    convert! h using 1"
    before[83] = "    convert ih.sub (hasSum_pi_single ((m : ℤ) + 1) (((m : ℝ) + 1) * varpi ((m : ℤ) + 1))) using 1"
    after[83] = "    convert! ih.sub (hasSum_pi_single ((m : ℤ) + 1) (((m : ℝ) + 1) * varpi ((m : ℤ) + 1))) using 1"
  }
  if (file == "CollatzPosDens/CharSum/ChBlockWeight.lean") {
    before[125] = "  simpa [nsmul_eq_mul, mul_comm] using"
    after[125] = "  have aux (l : List ℤ) (hl : ∀ a ∈ l, 2 ≤ a) : 2 * (l.length : ℤ) ≤ l.sum := by\n    induction l with\n    | nil => simp\n    | cons a l ih =>\n      have ha := hl a (List.mem_cons.mpr (Or.inl rfl))\n      have hs := ih (fun b hb => hl b (List.mem_cons.mpr (Or.inr hb)))\n      rw [List.length_cons, List.sum_cons]\n      omega"
    before[126] = "    β.1.length_nsmul_le_sum 2 fun a ha ↦ two_le_of_chBlockWeight_ne_zero hβ ha"
    after[126] = "  exact aux β.1 fun _ ha => two_le_of_chBlockWeight_ne_zero hβ ha"
  }
  if (file == "CollatzPosDens/CharSum/ChExpCubic.lean") {
    before[64] = "        convert ((((hd x).sub_const 1).add (hasDerivAt_id' x)).sub"
    after[64] = "        have hder := ((((hd x).sub_const 1).add (hasDerivAt_id' x)).sub"
    before[65] = "          ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6) using 1"
    after[65] = "          ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 6)"
    before[66] = "        push_cast"
    after[66] = "        refine hder.congr_deriv ?_"
    before[67] = "        ring)"
    after[67] = "        norm_num <;> ring)"
  }
  if (file == "CollatzPosDens/FirstCrossing/FcTiltMaximal.lean") {
    before[143] = "    convert (hasSum_geometric_of_lt_one (by positivity) (by linarith : y / 2 < 1)).mul_left"
    after[143] = "    convert! (hasSum_geometric_of_lt_one (by positivity) (by linarith : y / 2 < 1)).mul_left"
  }
  if (file == "CollatzPosDens/Renewal/RnCrossLaw.lean") {
    before[320] = "  convert hS.mul hH (hS.summable.mul_of_nonneg hH.summable (crossLaw_indicator_nonneg _)"
    after[320] = "  convert! hS.mul hH (hS.summable.mul_of_nonneg hH.summable (crossLaw_indicator_nonneg _)"
  }
  if (file == "CollatzPosDens/Renewal/RnHoldMass.lean") {
    before[50] = "  convert (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
    after[50] = "  convert! (hasSum_geometric_of_lt_one (r := (11 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left"
  }
  if (file == "CollatzPosDens/Renewal/RnJointPgfValue.lean") {
    before[187] = "  convert ((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x)"
    after[187] = "  convert! ((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := x)"
  }
  if (file == "CollatzPosDens/Renewal/RnMgfSummable.lean") {
    before[54] = "  convert (hasSum_geometric_of_lt_one (r := 11 / 16 * exp t) (by positivity)"
    after[54] = "  convert! (hasSum_geometric_of_lt_one (r := 11 / 16 * exp t) (by positivity)"
  }
  if (file == "CollatzPosDens/Renewal/RnPascalTail.lean") {
    before[53] = "    convert ih.sub (hasSum_pi_single ((m : ℤ) + 1) (varpi ((m : ℤ) + 1))) using 1"
    after[53] = "    convert! ih.sub (hasSum_pi_single ((m : ℤ) + 1) (varpi ((m : ℤ) + 1))) using 1"
  }
  if (file == "CollatzPosDens/Renewal/RnPascalTotal.lean") {
    before[78] = "  convert h using 1"
    after[78] = "  convert! h using 1"
  }
  if (file == "CollatzPosDens/Renewal/RnRawMass.lean") {
    before[57] = "/-- The words `c = (c₁, …, c_k) ∈ ℤ^k` with every letter `c_i ≥ 2` and `c₁ + ⋯ + c_k = t`, as a"
    after[57] = "attribute [-instance] Int.instConditionallyCompleteLinearOrder in\n/-- The words `c = (c₁, …, c_k) ∈ ℤ^k` with every letter `c_i ≥ 2` and `c₁ + ⋯ + c_k = t`, as a"
  }
  if (file == "CollatzPosDens/Renewal/RnStraddle.lean") {
    before[140] = "    · convert (hasSum_varpi_indicator_Ioi (t - h)).mul_left (∏ i, varpi (d i)) using 1"
    after[140] = "    · convert! (hasSum_varpi_indicator_Ioi (t - h)).mul_left (∏ i, varpi (d i)) using 1"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrCapFactor.lean") {
    before[48] = "  ite_eq_left_of_eq_true _ _ (eq_true ⟨h₁, h₂⟩)"
    after[48] = "  if_pos ⟨h₁, h₂⟩"
    before[53] = "  ite_eq_right_of_eq_false _ _ (eq_false h)"
    after[53] = "  if_neg h"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrTreeCostLeaves.lean") {
    before[118] = "  convert h1 using 1"
    after[118] = "  convert! h1 using 1"
  }
  # Later r2 diagnostics and the corresponding product estimates.
  if (file == "CollatzPosDens/Case3/C3PacketPotential.lean") {
    before[335] = "    ⟨rfl, rfl⟩ <;> rw [c3NarrowTable, c3GapN.eq_1] <;> norm_num [c3NarrowGapRowsN]"
    after[335] = "    ⟨rfl, rfl⟩ <;> rw [c3NarrowTable, c3GapN.eq_1] <;> norm_num [c3NarrowGapRowsN,\n      show (1 : ℤ).toNat = 1 from rfl, show (2 : ℤ).toNat = 2 from rfl,\n      show (3 : ℤ).toNat = 3 from rfl, show (4 : ℤ).toNat = 4 from rfl,\n      show (5 : ℤ).toNat = 5 from rfl, show (6 : ℤ).toNat = 6 from rfl,\n      show (7 : ℤ).toNat = 7 from rfl, show (8 : ℤ).toNat = 8 from rfl]"
  }
  if (file == "CollatzPosDens/CharSum/ChEnvelopeRhs.lean") {
    before[56] = "    exact Finset.prod_le_one₀ (fun i _ ↦ (chPairFactor_mem_Icc _ _ _ _ _).1)"
    after[56] = "    exact Finset.prod_le_one (fun i _ ↦ (chPairFactor_mem_Icc _ _ _ _ _).1)"
  }
  if (file == "CollatzPosDens/CharSum/ChEnvelopeRhsRange.lean") {
    before[60] = "  exact mul_le_of_le_one_right (hvarpi b) <| Finset.prod_le_one₀"
    after[60] = "  exact mul_le_of_le_one_right (hvarpi b) <| Finset.prod_le_one"
  }
  if (file == "CollatzPosDens/CharSum/ChFactorPenalty.lean") {
    before[53] = "  refine Finset.prod_le_prod₀ (fun i _ => (chRawFactor_mem_Icc n ξ _ _).1) fun i _ => ?_"
    after[53] = "  refine Finset.prod_le_prod (fun i _ => (chRawFactor_mem_Icc n ξ _ _).1) fun i _ => ?_"
  }
  if (file == "CollatzPosDens/CharSum/ChPenalty.lean") {
    before[145] = "  refine Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => ?_"
    after[145] = "  refine Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun _ _ => ?_"
  }
  if (file == "CollatzPosDens/CharSum/ChQfinite.lean") {
    before[104] = "    refine Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_"
    after[104] = "    refine Finset.prod_le_one (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_"
    before[151] = "    Finset.prod_le_one₀ (fun _ _ ↦ mul_nonneg (chWhiteFactor_nonneg _ _ _ _)"
    after[151] = "    Finset.prod_le_one (fun _ _ ↦ mul_nonneg (chWhiteFactor_nonneg _ _ _ _)"
  }
  if (file == "CollatzPosDens/FirstCrossing/FcLateSurvival.lean") {
    before[223] = "    _ ≤ ∏ j ∈ Finset.range s, p j := Finset.prod_le_prod fun _ _ => tsub_tsub_le"
    after[223] = "    _ ≤ ∏ j ∈ Finset.range s, p j := Finset.prod_le_prod' fun _ _ => tsub_tsub_le"
  }
  if (file == "CollatzPosDens/Seed/S05LaterBlocksMass.lean") {
    before[81] = "      Finset.prod_le_prod₀ (fun i hi => hy.2 i hi) fun i hi => hyx.2 i hi"
    after[81] = "      Finset.prod_le_prod (fun i hi => hy.2 i hi) fun i hi => hyx.2 i hi"
    before[84] = "      Finset.prod_le_one₀ (fun i hi => (hy.2 i hi).trans (hyx.2 i hi)) fun i hi => hx.2 i hi"
    after[84] = "      Finset.prod_le_one (fun i hi => (hy.2 i hi).trans (hyx.2 i hi)) fun i hi => hx.2 i hi"
  }
  if (file == "CollatzPosDens/StoppingTrace/TrTreeLeafReward.lean") {
    before[133] = "        refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_"
    after[133] = "        refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_"
  }
  if (file == "Level/FormA/Cover.lean") {
    before[255] = "            prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_blk_le hW hc0 hc.2 j"
    after[255] = "            Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => norm_blk_le hW hc0 hc.2 j"
  }
}
{
  if (FNR in before) {
    if ($0 != before[FNR]) {
      print "Unexpected source at " file ":" FNR > "/dev/stderr"
      exit 1
    }
    $0 = after[FNR]
    delete before[FNR]
    changed++
  }
  if ($NF == "Mathlib.Basic.Real.Basic" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.Basic\.Real\.Basic$/, "Mathlib.Data.Real.Basic")
    changed++
  }
  if ($NF == "Mathlib.Basic.ENNReal.Real" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.Basic\.ENNReal\.Real$/, "Mathlib.Data.ENNReal.Real")
    changed++
  }
  if ($NF == "Mathlib.InformationTheory.Coding.PrefixFree" && $0 ~ /^(public )?import /) {
    sub(/Mathlib\.InformationTheory\.Coding\.PrefixFree$/, "JC433PrefixFree")
    changed++
  }
  print
}
END {
  for (line in before) {
    print "Missing source at " file ":" line > "/dev/stderr"
    exit 1
  }
  if (!changed) {
    print "No match in " file > "/dev/stderr"
    exit 1
  }
}
