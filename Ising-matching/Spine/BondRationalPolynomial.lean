import Spine.BondAlgebraicRealization
open scoped BigOperators
namespace IsingMatching
noncomputable def bondCPolynomial (R : ℕ) : Polynomial ℚ := by
  classical
  exact ∑ A ∈ (bondEdges R).powerset, if boundaryConnected R A then Polynomial.X ^ A.card else 0
noncomputable def bondZPolynomial (R : ℕ) : Polynomial ℚ :=
  (1 + Polynomial.X) ^ (bondEdges R).card
noncomputable def bondFPolynomial (R : ℕ) : Polynomial ℚ :=
  Polynomial.C ((R : ℚ)+1) * bondCPolynomial R - bondZPolynomial R
theorem BOND_C_POLYNOMIAL_EVAL (R : ℕ) (v : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) v (bondCPolynomial R) = bondC R v := by
  classical
  unfold bondCPolynomial bondC
  rw [Polynomial.eval₂_finset_sum]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases h : boundaryConnected R A <;> simp [h]
theorem BOND_Z_POLYNOMIAL_EVAL (R : ℕ) (v : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) v (bondZPolynomial R) = bondZ R v := by
  simp [bondZPolynomial,bondZ]
theorem BOND_F_POLYNOMIAL_EVAL (R : ℕ) (v : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) v (bondFPolynomial R) = bondF R v := by
  simp [bondFPolynomial,bondF,BOND_C_POLYNOMIAL_EVAL,BOND_Z_POLYNOMIAL_EVAL]
theorem BOND_RATIONAL_POLYNOMIAL_ROOT (n : ℕ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) (selectedBondActivity n) (bondFPolynomial (n+1)) = 0 := by
  rw [BOND_F_POLYNOMIAL_EVAL]
  exact BOND_ALGEBRAIC_ROOT_REALIZATION n
end IsingMatching
