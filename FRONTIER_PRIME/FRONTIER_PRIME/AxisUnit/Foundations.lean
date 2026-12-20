import FRONTIER_PRIME.AxisUnit.Linear
import FRONTIER_PRIME.AxisUnit.Uniqueness

/-! Affine contributions to the scaled moments and the main term. -/

set_option autoImplicit false

namespace FrontierPrime.AU

private theorem monomial_moment (k d : ℕ) :
    moment k (fun t => t ^ d) = 1 / (2 * (k : ℝ) + (d : ℝ) + 1) := by
  unfold moment
  simp only [← pow_add]
  rw [integral_pow (2 * k + d), one_pow,
    zero_pow (show 2 * k + d + 1 ≠ 0 by omega), sub_zero]
  push_cast <;> ring

private theorem affine_moment (k : ℕ) (a b : ℝ) :
    scale k * moment k (fun t => a * t ^ 3 + b * t ^ 4) =
      (s k + 1) * a + s k * b := by
  have h3 : ContinuousOn (fun t : ℝ => a * t ^ 3) (Set.Icc 0 1) := by fun_prop
  have h4 : ContinuousOn (fun t : ℝ => b * t ^ 4) (Set.Icc 0 1) := by fun_prop
  have hd3 : 2 * (k : ℝ) + ((3 : ℕ) : ℝ) + 1 = s k := by
    unfold s
    push_cast
    ring
  have hd4 : 2 * (k : ℝ) + ((4 : ℕ) : ℝ) + 1 = s k + 1 := by
    unfold s
    push_cast
    ring
  have hs : 0 < s k := by unfold s; positivity
  have hs1 : 0 < s k + 1 := by positivity
  rw [moment_add k h3 h4, moment_mul k a (fun t => t ^ 3),
    moment_mul k b (fun t => t ^ 4), monomial_moment k 3, monomial_moment k 4,
    hd3, hd4, scale]
  field_simp <;> ring

/-- The two affine terms determine a cubic plus a quartic. In the height
variable these give a linear function whose unit increments cancel. -/
theorem affine_null {F : ℝ → ℝ} (hc : ContinuousOn F (Set.Icc 0 1)) (a b : ℝ)
    (h : ∀ k, scale k * moment k F = (s k + 1) * a + s k * b)
    (v : ℕ) (hv : 2 ≤ v) : readout v F = 0 := by
  let P : ℝ → ℝ := fun t => a * t ^ 3 + b * t ^ 4
  have hp : ContinuousOn P (Set.Icc 0 1) := by unfold P; fun_prop
  have hm : ∀ k, moment k (fun t => F t - P t) = 0 := by
    intro k
    have hs : 0 < scale k := by unfold scale s; positivity
    rw [moment_sub k hc hp]
    exact sub_eq_zero.mpr (mul_left_cancel₀ hs.ne'
      ((h k).trans (affine_moment k a b).symm))
  have hzero := moments_unique (F := fun t => F t - P t) (hc.sub hp) hm
  have hh (x : ℝ) (hx : 1 ≤ x) : atHeight F x = a * x + b := by
    have hx0 : 0 < x := by linarith
    have hi : x⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨(inv_pos.mpr hx0).le, ?_⟩
      rw [← one_div, div_le_iff₀ hx0, one_mul]
      exact hx
    have he : F x⁻¹ = P x⁻¹ := sub_eq_zero.mp (hzero _ hi)
    rw [atHeight, he]
    unfold P
    field_simp <;> ring
  have hv' : (2 : ℝ) ≤ v := by exact_mod_cast hv
  rw [readout, hh ((v : ℝ) + 1) (by linarith), hh (v : ℝ) (by linarith),
    hh 2 (by norm_num), hh 1 le_rfl]
  ring

theorem main_moment (k : ℕ) :
    scale k * moment k mainProfile = 1 / (s k - 1) + s k / 2 + 1 := by
  have he : mainProfile = fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 := by
    funext t
    unfold mainProfile
    ring
  have hd : 2 * (k : ℝ) + ((2 : ℕ) : ℝ) + 1 = s k - 1 := by
    unfold s
    push_cast
    ring
  have hs : 0 < s k - 1 := by rw [← hd]; positivity
  rw [he, moment_mul k (1 / 2) (fun t => t ^ 2), monomial_moment k 2, hd, scale]
  field_simp <;> ring

theorem main_read (v : ℕ) (hv : 2 ≤ v) :
    readout v mainProfile = (v : ℝ) - 1 := by
  have hh (x : ℝ) (hx : 0 < x) : atHeight mainProfile x = x ^ 2 / 2 := by
    unfold atHeight mainProfile
    field_simp <;> ring
  have hv' : 0 < (v : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [readout, hh ((v : ℝ) + 1) (by positivity), hh (v : ℝ) hv',
    hh 2 (by norm_num), hh 1 zero_lt_one]
  ring

end FrontierPrime.AU
