import Spine.BondRationalPolynomial

namespace IsingMatching

/-- The rational polynomial equation underlying the inverse branch.
This is not yet a Siegel G-function classification. -/
noncomputable def bondHomotopyPolynomial (R : ℕ) (u z : ℚ) : Polynomial ℚ :=
  bondFPolynomial R -
    Polynomial.C ((1-z) * (bondFPolynomial R).eval u)

theorem BOND_HOMOTOPY_AT_ANCHOR (R : ℕ) (u : ℚ) :
    (bondHomotopyPolynomial R u 0).eval u = 0 := by
  simp [bondHomotopyPolynomial]

theorem BOND_HOMOTOPY_AT_ONE (R : ℕ) (u : ℚ) :
    bondHomotopyPolynomial R u 1 = bondFPolynomial R := by
  simp [bondHomotopyPolynomial]

theorem BOND_HOMOTOPY_SELECTED_ROOT (n : ℕ) (u : ℚ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) (selectedBondActivity n)
      (bondHomotopyPolynomial (n+1) u 1) = 0 := by
  rw [BOND_HOMOTOPY_AT_ONE]
  exact BOND_RATIONAL_POLYNOMIAL_ROOT n

end IsingMatching
