import FRONTIER_PRIME.AxisUnit.Linear

/-! The three archimedean profiles recover the unit increments of
x log x and its two translates. Their endpoint values use 0 log 0 = 0. -/

namespace FrontierPrime.AU
set_option autoImplicit false

private theorem shifted_cont (u : ℝ → ℝ) (hu : Continuous u) :
    Continuous (fun t : ℝ => t ^ 3 * (u t * (Real.log (u t) - Real.log t))) := by
  have he : (fun t : ℝ => t ^ 3 * (u t * (Real.log (u t) - Real.log t))) =
      (fun t : ℝ => t ^ 3 * (u t * Real.log (u t)) - u t * (t ^ 2 * (t * Real.log t))) := by
    funext t
    ring
  rw [he]
  exact ((continuous_id.pow 3).mul (Real.continuous_mul_log.comp hu)).sub
    (hu.mul ((continuous_id.pow 2).mul Real.continuous_mul_log))

theorem arch_cont :
    ContinuousOn logProfile (Set.Icc 0 1) ∧
    ContinuousOn minusProfile (Set.Icc 0 1) ∧
    ContinuousOn plusProfile (Set.Icc 0 1) := by
  have hl : Continuous logProfile := by
    have he : logProfile = fun t : ℝ => -(t ^ 2 * (t * Real.log t)) := by
      funext t
      unfold logProfile
      ring
    rw [he]
    exact ((continuous_id.pow 2).mul Real.continuous_mul_log).neg
  exact ⟨hl.continuousOn,
    (shifted_cont (fun t => 1 - t) (continuous_const.sub continuous_id)).continuousOn,
    (shifted_cont (fun t => 1 + t) (continuous_const.add continuous_id)).continuousOn⟩

private theorem shifted_height (x y : ℝ) (hx : x ≠ 0) :
    x ^ 4 * (x⁻¹ ^ 3 * (y / x * (Real.log (y / x) - Real.log x⁻¹))) = y * Real.log y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [Real.log_div hy hx, Real.log_inv, sub_neg_eq_add, sub_add_cancel]
  field_simp <;> ring

private theorem log_height (x : ℝ) (hx : x ≠ 0) :
    atHeight logProfile x = x * Real.log x := by
  unfold atHeight logProfile
  rw [Real.log_inv]
  field_simp <;> ring

private theorem minus_height (x : ℝ) (hx : x ≠ 0) :
    atHeight minusProfile x = (x - 1) * Real.log (x - 1) := by
  unfold atHeight minusProfile
  rw [show 1 - x⁻¹ = (x - 1) / x by field_simp <;> ring]
  exact shifted_height x (x - 1) hx

private theorem plus_height (x : ℝ) (hx : x ≠ 0) :
    atHeight plusProfile x = (x + 1) * Real.log (x + 1) := by
  unfold atHeight plusProfile
  rw [show 1 + x⁻¹ = (x + 1) / x by field_simp <;> ring]
  exact shifted_height x (x + 1) hx

theorem arch_read (r c v : ℕ) (hv : 2 ≤ v) :
    -readout v logProfile + ((r : ℝ) / 2 + (c : ℝ)) * readout v minusProfile +
      (r : ℝ) / 2 * readout v plusProfile = UC.arch r c v := by
  have hv0 : (v : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < v) : (0 : ℝ) < v).ne'
  have hv1 : (v : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  unfold readout UC.arch UC.logStep
  rw [log_height _ hv1, log_height _ hv0, log_height _ h2, log_height _ one_ne_zero,
    minus_height _ hv1, minus_height _ hv0, minus_height _ h2, minus_height _ one_ne_zero,
    plus_height _ hv1, plus_height _ hv0, plus_height _ h2, plus_height _ one_ne_zero,
    show (v : ℝ) + 1 - 1 = v by ring, show (v : ℝ) - 1 + 1 = v by ring]
  norm_num

end FrontierPrime.AU
