import OZDI_asym.FixedOdd

/-! A linear integer test for the consecutive derivative pair at odd orders. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

/-- At order `2 * m + 1` the integral model predicts the ratio `m + 1`. -/
def witness (m : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 + MvPolynomial.C ((m : ℤ) + 1) * MvPolynomial.X 0

private theorem witness_height (m : ℕ) :
    ((↑(2 * m + 1 : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 := by
  push_cast
  ring

theorem witness_bounds (m : ℕ) :
    (witness m).totalDegree = 1 ∧
      ∀ d ∈ (witness m).support,
        |(((witness m).coeff d : ℤ) : ℝ)| ≤ ((↑(2 * m + 1 : ℕ) : ℝ) + 1) / 2 := by
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    simpa [Finsupp.single_eq_single_iff] using (show (0 : Fin 2) ≠ 1 by decide)
  have hy : ((witness m).coeff (Finsupp.single (1 : Fin 2) 1) : ℤ) = 1 := by
    rw [witness, MvPolynomial.coeff_add, MvPolynomial.coeff_X_same,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_neg hne, mul_zero, add_zero]
  constructor
  · apply le_antisymm
    · unfold witness
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_X (R := ℤ) (1 : Fin 2)).le
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    · have hmem : Finsupp.single (1 : Fin 2) 1 ∈ (witness m).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hy]; exact one_ne_zero)
      simpa only [Finsupp.sum_single_index] using MvPolynomial.le_totalDegree hmem
  · intro d _hd
    rw [witness_height]
    by_cases h : Finsupp.single (1 : Fin 2) 1 = d
    · subst d
      rw [hy, Int.cast_one, abs_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg m)
    rw [witness, MvPolynomial.coeff_add, MvPolynomial.coeff_X, if_neg h, zero_add,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    by_cases hx : Finsupp.single (0 : Fin 2) 1 = d
    · rw [if_pos hx, mul_one, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 1)]
    · rw [if_neg hx, mul_zero, Int.cast_zero, abs_zero]
      positivity

theorem witness_eval (m : ℕ) (u : Fin 2 → ℂ) :
    MvPolynomial.aeval u (witness m) =
      u 1 + ((((↑(2 * m + 1 : ℕ) : ℝ) + 1) / 2 : ℝ) : ℂ) * u 0 := by
  rw [witness_height]
  simp [witness, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

end Secondgen.Admission.FixedOdd

end
