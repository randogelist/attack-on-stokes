import Spine.BondAnchorPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
namespace IsingMatching
noncomputable def bondInverseEquation (R : ℕ) (u : ℚ) (T : PowerSeries ℚ) : Prop :=
  Polynomial.eval₂ (PowerSeries.C) T (bondAnchorPolynomial R u) =
    -(PowerSeries.C ((bondFPolynomial R).eval u)) * PowerSeries.X
theorem BOND_INVERSE_EQUATION_TRANSLATE (R : ℕ) (u : ℚ) (T : PowerSeries ℚ) :
    bondInverseEquation R u T ↔
      Polynomial.eval₂ PowerSeries.C (PowerSeries.C u + T) (bondFPolynomial R) =
        (1 - PowerSeries.X) * PowerSeries.C ((bondFPolynomial R).eval u) := by
  unfold bondInverseEquation bondAnchorPolynomial
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
  constructor <;> intro h
  · linear_combination h
  · linear_combination h
end IsingMatching
