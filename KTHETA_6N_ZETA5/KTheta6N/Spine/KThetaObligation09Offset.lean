import KTheta6N.Spine.KThetaH1OffsetLower
import KTheta6N.Spine.KThetaH1EnergyScalarBridge

/-!
Elementary lower bound for the exact common witness's logarithmic offset.

This candidate follows the attached obligation-9 paper derivation directly:
the only bound on log 2 used here is log 2 ≤ 2 - 1.  No finite log
certificate or arctangent input is assumed in these statements.  The file is
uncompiled and unaudited on Lean 4.34.0-rc1.
-/

namespace KTheta.Obligation09Offset
noncomputable section

set_option maxRecDepth 4096 in
theorem radius_ge_one_sixteenth (j : Fin 10) :
    (1/16 : ℝ) ≤ MoEnergyAmend.comparisonRadius j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii]

theorem radius_log_ge_neg_ten (j : Fin 10) :
    -(10 : ℝ) ≤ Real.log ((MoEnergyAmend.comparisonRadius j)^2 / 4) := by
  have hr := radius_ge_one_sixteenth j
  have hbase : (1/1024 : ℝ) ≤ (MoEnergyAmend.comparisonRadius j)^2 / 4 := by
    nlinarith [sq_nonneg (MoEnergyAmend.comparisonRadius j - 1/16)]
  have hmono := Real.log_le_log (show (0:ℝ) < 1/1024 by norm_num) hbase
  have hid : (1/1024 : ℝ) = ((2:ℝ)^10)⁻¹ := by norm_num
  have hlog : Real.log (1/1024 : ℝ) = -10*Real.log (2:ℝ) := by
    rw [hid, Real.log_inv, Real.log_pow] <;> norm_num
  have htwo : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  linarith

/-- Actual offset from the exact common potential used in obligations 8--10. -/
theorem offset_lower : -(15 : ℝ) ≤ H1EnergyScalarBridge.offset := by
  have h := H1OffsetLower.proposedOffset_lower radius_log_ge_neg_ten
  simpa only [H1OffsetLower.proposedOffset, H1EnergyScalarBridge.offset,
    H1EnergyScalarBridge.lrad] using h

end
end KTheta.Obligation09Offset
