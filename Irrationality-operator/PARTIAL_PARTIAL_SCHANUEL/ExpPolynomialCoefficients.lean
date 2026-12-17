import Mathlib.Algebra.Polynomial.Degree.Operations
import PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- A nonzero scalar multiplication preserves polynomial natDegree. -/
theorem natDegree_C_mul_of_ne_zero
    {c : ℂ} (hc : c ≠ 0) (p : Polynomial ℂ) :
    (Polynomial.C c * p).natDegree = p.natDegree := by
  have hu : IsUnit c := isUnit_iff_ne_zero.mpr hc
  exact Polynomial.natDegree_C_mul_of_isUnit hu p

/-- Below the selected frequency m, the coefficient transformation
p ↦ p' + (j-m)p preserves degree and nonzeroness. -/
theorem expFrequencyStep_natDegree
    {j m : ℕ} (hjm : j < m) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (expFrequencyStep j m p).natDegree = p.natDegree := by
  have hc : (j : ℂ) - (m : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hjm))
  have hscalar :
      (Polynomial.C ((j : ℂ) - (m : ℂ)) * p).natDegree = p.natDegree :=
    natDegree_C_mul_of_ne_zero hc p
  have hder : p.derivative.natDegree < p.natDegree :=
    Polynomial.natDegree_derivative_lt (by
      intro h
      exact hp ((Polynomial.eq_C_of_derivative_eq_zero
        ((Polynomial.derivative_eq_zero).2 h)).symm))
  rw [expFrequencyStep, add_comm,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hder]
  exact hscalar

/-- Iterated lower-frequency coefficient elimination never annihilates
a nonzero polynomial. -/
theorem expFrequencyStep_ne_zero
    {j m : ℕ} (hjm : j < m) {p : Polynomial ℂ} (hp : p ≠ 0) :
    expFrequencyStep j m p ≠ 0 := by
  intro hz
  have hdeg := expFrequencyStep_natDegree hjm p hp
  rw [hz, Polynomial.natDegree_zero] at hdeg
  have hpdeg : 0 < p.natDegree := by
    by_contra h
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_not_pos h
    have hder : p.derivative = 0 :=
      (Polynomial.derivative_eq_zero).2 h0
    have hconst : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_derivative_eq_zero hder
    exact hp (by rw [hconst]; simp)
  omega

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
