import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- The polynomial coefficient transformation induced by d/dw - m
on a term p(w) exp(j*w). -/
def expFrequencyStep (j m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative + Polynomial.C ((j : ℂ) - (m : ℂ)) * p

/-- Below the top frequency, one differential-elimination step preserves
the polynomial degree and in particular nonzeroness. -/
theorem expFrequencyStep_natDegree
    {j m : ℕ} (hjm : j ≠ m) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (expFrequencyStep j m p).natDegree = p.natDegree := by
  have hc : ((j : ℂ) - (m : ℂ)) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hjm
  have hmul : (Polynomial.C ((j : ℂ) - (m : ℂ)) * p).natDegree = p.natDegree := by
    simp [hc]
  by_cases hdeg : p.natDegree = 0
  · have hder : p.derivative = 0 := (Polynomial.derivative_eq_zero).2 hdeg
    simp [expFrequencyStep, hder, hmul]
  · apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_derivative_le]
    exact Nat.sub_one_lt (Nat.pos_of_ne_zero hdeg)

/-- Consequently the lower-frequency transformation cannot kill a
nonzero coefficient polynomial. -/
theorem expFrequencyStep_ne_zero
    {j m : ℕ} (hjm : j ≠ m) {p : Polynomial ℂ} (hp : p ≠ 0) :
    expFrequencyStep j m p ≠ 0 := by
  intro h
  have hdeg := expFrequencyStep_natDegree hjm p hp
  rw [h, Polynomial.natDegree_zero] at hdeg
  exact (Polynomial.natDegree_pos_iff_degree_pos.mpr (by
    have : p.natDegree ≠ 0 := by
      intro hz
      have hder : p.derivative = 0 := (Polynomial.derivative_eq_zero).2 hz
      have : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hder
      exact hp (by simpa using this)
    exact Nat.pos_of_ne_zero this)) (Nat.ne_of_gt (by omega))

/-- At the top frequency, d/dw - m lowers the coefficient polynomial
to its ordinary derivative. -/
@[simp] theorem expFrequencyStep_top (m : ℕ) (p : Polynomial ℂ) :
    expFrequencyStep m m p = p.derivative := by
  simp [expFrequencyStep]

/-- Repeated top-frequency elimination kills a polynomial coefficient
after one more step than its degree. -/
theorem iterate_derivative_kills (p : Polynomial ℂ) :
    (Polynomial.derivative^[p.natDegree + 1]) p = 0 := by
  apply Polynomial.eq_zero_of_natDegree_lt
  have h := Polynomial.natDegree_iterate_derivative p (p.natDegree + 1)
  simpa using h

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
