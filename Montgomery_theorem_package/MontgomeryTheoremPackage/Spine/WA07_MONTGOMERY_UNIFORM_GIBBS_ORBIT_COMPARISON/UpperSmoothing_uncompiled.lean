import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

theorem upperBlockY_pos (Y : ℕ) :
    0 < upperBlockY Y := by
  unfold upperBlockY
  positivity

theorem upperSmoothingRadius_pos (Y : ℕ) :
    0 < upperSmoothingRadius Y := by
  unfold upperSmoothingRadius
  exact mul_pos (Real.exp_pos _) (inv_pos.mpr (sq_pos_of_pos (upperBlockY_pos Y)))

theorem upperTerminalHeight_pos (Y : ℕ) :
    0 < upperTerminalHeight Y := by
  unfold upperTerminalHeight
  exact mul_pos (Real.exp_pos _) (pow_pos (upperBlockY_pos Y) _)

/-- The explicit Fejer multiplier is nonnegative. -/
theorem upperFejerWeight_nonneg (Y : ℕ) (γ : ℝ) :
    0 ≤ upperFejerWeight Y γ := by
  unfold upperFejerWeight
  positivity

/-- The explicit Fejer multiplier is bounded by one. -/
theorem upperFejerWeight_le_one (Y : ℕ) (γ : ℝ) :
    upperFejerWeight Y γ ≤ 1 := by
  unfold upperFejerWeight
  have h := Real.abs_sinc_le_one (upperSmoothingRadius Y * γ / 2)
  nlinarith [sq_nonneg (Real.sinc (upperSmoothingRadius Y * γ / 2))]

/-- Basic inverse-square decay of the explicit sinc^2 multiplier. -/
theorem upperFejerWeight_le_inv_sq
    (Y : ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    upperFejerWeight Y γ ≤
      4 / (upperSmoothingRadius Y * |γ|) ^ 2 := by
  have hr : upperSmoothingRadius Y ≠ 0 :=
    (upperSmoothingRadius_pos Y).ne'
  have hx : upperSmoothingRadius Y * γ / 2 ≠ 0 := by
    field_simp [hr, hγ]
  have hs :
      |Real.sinc (upperSmoothingRadius Y * γ / 2)| ≤
        |upperSmoothingRadius Y * γ / 2|⁻¹ := by
    rw [Real.sinc_of_ne_zero hx, abs_div]
    have hsin := Real.abs_sin_le_one (upperSmoothingRadius Y * γ / 2)
    exact (div_le_div_iff_of_pos_right (abs_pos.mpr hx)).2 hsin
  unfold upperFejerWeight
  have hs2 := sq_le_sq₀ (abs_nonneg _) hs
  rw [sq_abs] at hs2
  calc
    Real.sinc (upperSmoothingRadius Y * γ / 2) ^ 2
      ≤ |upperSmoothingRadius Y * γ / 2|⁻¹ ^ 2 := hs2
    _ = 4 / (upperSmoothingRadius Y * |γ|) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (upperSmoothingRadius_pos Y),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      field_simp [hr, abs_ne_zero.mpr hγ]
      ring

/--
Exact scale identity behind the shortened terminal cutoff:
r_Y * T_Y = Y_shift^2.
-/
theorem upperSmoothingRadius_mul_terminalHeight (Y : ℕ) :
    upperSmoothingRadius Y * upperTerminalHeight Y =
      (upperBlockY Y) ^ 2 := by
  have hB := (upperBlockY_pos Y).ne'
  unfold upperSmoothingRadius upperTerminalHeight
  rw [← Real.exp_add]
  have he : -(upperBlockY Y) + upperBlockY Y = 0 := by ring
  rw [he, Real.exp_zero]
  field_simp [hB]
  ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
