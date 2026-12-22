import URHConditional.main
import Mathlib

/-! Positivity of a two-coordinate restriction by a rational determinant test. -/
set_option autoImplicit false

namespace URHConditional.Pivot

private theorem pair_square_pos (A B C : ℚ) (ha : 0 < A)
    (hdet : 0 < A * C - B^2) (x y : ℚ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x * A * x + x * B * y + y * B * x + y * C * y := by
  have identity :
      A * (x * A * x + x * B * y + y * B * x + y * C * y) =
        (A * x + B * y)^2 + (A * C - B^2) * y^2 := by ring
  apply (mul_pos_iff_of_pos_left ha).mp
  rw [identity]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := hne.resolve_right (fun h => h hy)
    subst y
    simpa using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hdet (sq_pos_of_ne_zero hy))

/-- Clear the positive denominators before factoring the determinant. -/
private theorem pair_raw_pos (a b u v : ℚ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (h₁ : a * u < b * v) (h₂ : a * v < b * u)
    (x y : ℚ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x * ((u + u) / a) * x + x * ((u + v) / ((a + b) / 2)) * y +
      y * ((u + v) / ((a + b) / 2)) * x + y * ((v + v) / b) * y := by
  have hdet : 0 < (u + u) / a * ((v + v) / b) -
      ((u + v) / ((a + b) / 2))^2 := by
    rw [sub_pos, div_pow, div_mul_div_comm]
    have hmid : 0 < ((a + b) / 2)^2 := by positivity
    apply (div_lt_div_iff₀ hmid (mul_pos ha hb)).mpr
    apply sub_pos.mp
    have identity :
        (u + u) * (v + v) * ((a + b) / 2)^2 - (u + v)^2 * (a * b) =
          (b * v - a * u) * (b * u - a * v) := by ring
    rw [identity]
    exact mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
  exact pair_square_pos _ _ _ (div_pos (add_pos hu hu) ha) hdet x y hne

/-- The two strict sample comparisons imply positivity on this pair of indices. -/
theorem pair_kernel_pos (c : Code) (m i j : ℕ) (hm : 0 < m) (hij : i < j)
    (hpos : 0 < sample c m i)
    (h₁ : (11 + 2*(i:ℚ)) * sample c m i < (11 + 2*(j:ℚ)) * sample c m j)
    (h₂ : (11 + 2*(i:ℚ)) * sample c m j < (11 + 2*(j:ℚ)) * sample c m i)
    (x y : ℚ) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < x * grid c m i i * x + x * grid c m i j * y +
      y * grid c m j i * x + y * grid c m j j * y := by
  have ha : 0 < 11 + 2 * (i : ℚ) := by positivity
  have hb : 0 < 11 + 2 * (j : ℚ) := by positivity
  have raw := pair_raw_pos _ _ _ _ ha hb hpos h₁ h₂ x y hne
  have mid : (11 + 2 * (i : ℚ) + (11 + 2 * (j : ℚ))) / 2 =
      11 + (i : ℚ) + (j : ℚ) := by ring
  rw [mid] at raw
  have hd : 0 < ((m : ℚ)⁻¹)^2 := by positivity
  have correction := mul_nonneg hd.le (add_nonneg (sq_nonneg x) (sq_nonneg y))
  unfold grid
  rw [if_pos rfl, if_neg hij.ne, if_neg (Ne.symm hij.ne), if_pos rfl]
  rw [show 11 + (i : ℚ) + (i : ℚ) = 11 + 2 * (i : ℚ) by ring,
      show 11 + (j : ℚ) + (j : ℚ) = 11 + 2 * (j : ℚ) by ring,
      add_right_comm (11 : ℚ) (j : ℚ) (i : ℚ), add_comm (sample c m j) (sample c m i)]
  convert add_pos_of_pos_of_nonneg raw correction using 1 <;> ring

end URHConditional.Pivot

#print axioms URHConditional.Pivot.pair_kernel_pos
