import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHHalfSamples

/-! The diagonal term of each half row bounds a nonnegative solution. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open OZDIAsym.OddDensity

/-- In row j the coefficient of y j is at least (1/2)^(2j+2), while
the entire nonnegative sum equals (1/3)^(2j+2). -/
theorem nonneg_one_bound {y : ℕ → ℝ} (hn : ∀ j, 0 ≤ y j) {j : ℕ} (hr : HalfRow y j) : |y j| ≤ 1 := by
  have hc : (1 : ℝ) ≤ ((2 * j + 2).choose (2 * j + 1) : ℝ) := by
    have h : 1 ≤ (2 * j + 2).choose (2 * j + 1) := Nat.choose_pos (by omega)
    exact_mod_cast h
  have hw : 0 < (1 / 2 : ℝ) ^ (2 * j + 2) := by positivity
  rw [abs_of_nonneg (hn j)]
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    (1 / 2 : ℝ) ^ (2 * j + 2) * y j
        ≤ ((2 * j + 2).choose (2 * j + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * j + 2) * y j :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw.le hc) (hn j)
    _ ≤ 1 / (3 : ℝ) ^ (2 * j + 2) :=
          le_hasSum hr j (fun i _ => mul_nonneg (by positivity) (hn i))
    _ ≤ (1 / 2 : ℝ) ^ (2 * j + 2) * 1 := by
          rw [mul_one, ← one_div_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem nonneg_half_bound {y : ℕ → ℝ} (hn : ∀ j, 0 ≤ y j) (hr : HalfRows y)
    (j : ℕ) : |y j| ≤ 1 := nonneg_one_bound hn (hr j)

/-- Nonnegativity and the half rows supply the uniform bound needed
in the direct difference criterion. -/
theorem nonneg_half_unique {y : ℕ → ℝ} (hn : ∀ j, 0 ≤ y j)
    (hr : HalfRows y) (hd : DirectBound y) : y = centered :=
  half_samples_unique ⟨1, nonneg_half_bound hn hr⟩ hr hd

#print axioms nonneg_half_bound
#print axioms nonneg_half_unique

end Secondgen.Admission.OddURH

end
