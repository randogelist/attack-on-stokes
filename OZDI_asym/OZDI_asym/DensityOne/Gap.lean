import OZDI_asym.DensityOne.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! The exact logarithmic comparison in equation (8). -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

theorem log_decay_le {K : ℕ} (hK : 0 < K) (R : ℕ) :
    Real.log (decay K R) ≤ -((R : ℝ) / K) := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hk1 : 1 ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  have hq : 2 * Real.log ((K : ℝ) / (K + 1 : ℝ)) ≤ -(1 / (K : ℝ)) := by
    calc
      _ ≤ 2 * ((K : ℝ) / (K + 1 : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity))
          (by norm_num)
      _ = -(2 / (K + 1 : ℝ)) := by field_simp <;> ring
      _ ≤ _ := neg_le_neg ((div_le_div_iff₀ hk (by positivity)).mpr (by linarith))
  unfold decay
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (R : ℝ) * (2 * Real.log ((K : ℝ) / (K + 1 : ℝ))) := by ring
    _ ≤ (R : ℝ) * -(1 / (K : ℝ)) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The entire cost before decay is C = W H (1 + M). -/
theorem gap_of_log {K R : ℕ} {C δ : ℝ} (hK : 0 < K) (hc : 0 < C) (hd : 0 < δ)
    (h : Real.log (C / δ) < (R : ℝ) / K) :
    C * decay K R < δ := by
  have hdec : 0 < decay K R := by unfold decay; positivity
  apply (Real.log_lt_log_iff (mul_pos hc hdec) hd).mp
  rw [Real.log_mul hc.ne' hdec.ne']
  rw [Real.log_div hc.ne' hd.ne'] at h
  linarith [log_decay_le hK R]

end Secondgen.Admission.OZDIAsym.DensityOne

end
