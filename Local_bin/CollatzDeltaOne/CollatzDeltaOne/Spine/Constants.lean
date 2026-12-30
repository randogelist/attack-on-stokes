import CollatzDeltaOne.Spine.Statement

/-! Prove the generic arithmetic identities before specializing the exponents.
No table of length L is evaluated. -/
set_option autoImplicit false
namespace CollatzDeltaOne
open Filter Topology

theorem drift_pos : 0 < drift :=
  half_pos (Real.log_pos (by norm_num : (1:ℝ) < 4/3))

private theorem ratio_pos (l q : ℕ) (hl : 0 < l) :
    0 < ((2 * (l : ℝ)) ^ q) / ((4 : ℝ) ^ (q * l)) := by
  have hc : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  exact div_pos (pow_pos (mul_pos (by norm_num) hc) _) (pow_pos (by norm_num) _)

theorem weight_pos : 0 < weight :=
  ratio_pos L Q (pow_pos (by decide : 0 < (3:ℕ)) (2 ^ 34 : ℕ))

theorem kappa_pos : 0 < kappa :=
  mul_pos (by norm_num : (0:ℝ) < 99/1000) weight_pos

theorem lower_pos : 0 < lower :=
  div_pos kappa_pos (mul_pos (by norm_num) drift_pos)

private theorem normalize (u w : ℝ) (hu : 0 < u) :
    (99 / 1000 * w) / (4 * (u / 2)) = (99 / (2000 * u)) * w := by
  field_simp
  <;> ring

theorem lower_formula :
    lower = 99 / (2000 * Real.log (4/3)) *
      (((2 * (L:ℝ)) ^ Q) / ((4:ℝ) ^ (Q * L))) :=
  normalize _ weight (Real.log_pos (by norm_num : (1:ℝ) < 4/3))

private theorem cancel_four {a k u : ℝ} (hu : 0 < u) (h : k ≤ 4 * a) :
    k / (4 * u) ≤ a / u := by
  rw [div_le_div_iff₀ (by positivity : 0 < 4 * u) hu]
  nlinarith only [mul_le_mul_of_nonneg_right h hu.le]

theorem lower_of_mass {A : ℝ} (ha : kappa ≤ 4 * A) :
    lower ≤ A / drift := cancel_four drift_pos ha

theorem forget_bound (h : CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨hp, δ, hδ, hu, ht⟩ := h
  exact ⟨δ, hp.trans_le hδ, hu, ht⟩

end CollatzDeltaOne
