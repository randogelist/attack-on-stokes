import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- The coefficient operator induced by d/dw - m on p(w) exp(j*w). -/
def expFrequencyStep (j m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative + Polynomial.C ((j : ℂ) - (m : ℂ)) * p

/-- At the top frequency, one elimination step is ordinary polynomial
differentiation. -/
@[simp] theorem expFrequencyStep_top (m : ℕ) (p : Polynomial ℂ) :
    expFrequencyStep m m p = p.derivative := by
  simp [expFrequencyStep]

/-- The ordinary derivative iterated more often than the polynomial
degree is zero (pinned Mathlib 4.33 theorem). -/
theorem iterate_derivative_kills (p : Polynomial ℂ) :
    (Polynomial.derivative^[p.natDegree + 1]) p = 0 := by
  apply Polynomial.iterate_derivative_eq_zero
  omega

/-- A lower-frequency coefficient operator preserves polynomial
degree, hence cannot kill a nonzero coefficient polynomial. -/
theorem expFrequencyStep_natDegree
    {j m : ℕ} (hjm : j < m) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (expFrequencyStep j m p).natDegree = p.natDegree := by
  have hc : ((j : ℂ) - (m : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_lt hjm)
  by_cases hdeg : p.natDegree = 0
  · have hder : p.derivative = 0 :=
      (Polynomial.derivative_eq_zero).2 hdeg
    simp [expFrequencyStep, hder, hc]
  · have hlt : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt hdeg
    rw [expFrequencyStep,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
    simp [hc]

theorem expFrequencyStep_ne_zero
    {j m : ℕ} (hjm : j < m) {p : Polynomial ℂ} (hp : p ≠ 0) :
    expFrequencyStep j m p ≠ 0 := by
  intro h
  have hdeg := expFrequencyStep_natDegree hjm p hp
  rw [h, Polynomial.natDegree_zero] at hdeg
  by_cases hpdeg : p.natDegree = 0
  · have hder : p.derivative = 0 :=
      (Polynomial.derivative_eq_zero).2 hpdeg
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_derivative_eq_zero hder
    have hcoeff : p.coeff 0 ≠ 0 := by
      intro hz
      apply hp
      rw [hpC, hz]
      simp
    have hc : ((j : ℂ) - (m : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_lt hjm)
    have hmul : Polynomial.C ((j : ℂ) - (m : ℂ)) * p ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp
    apply hmul
    simpa [expFrequencyStep, hder] using h
  · omega

/-- The finite-support exponential-polynomial independence theorem,
separated as a proof obligation from its analytic use. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∀ j ∈ S, p j ≠ 0) → S.Nonempty →
    ¬ ∀ w : ℂ,
      (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) = 0

/-- Pointwise derivative of one polynomial-exponential frequency. -/
theorem hasDerivAt_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    HasDerivAt
      (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z))
      ((expFrequencyStep j m p).eval w * Complex.exp ((j : ℂ) * w)
        + (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))) w := by
  have hp : HasDerivAt (fun z : ℂ => p.eval z) (p.derivative.eval w) w :=
    p.hasDerivAt w
  have he : HasDerivAt (fun z : ℂ => Complex.exp ((j : ℂ) * z))
      (Complex.exp ((j : ℂ) * w) * (j : ℂ)) w := by
    convert (Complex.hasDerivAt_exp ((j : ℂ) * w)).comp w
      (hasDerivAt_const_mul (j : ℂ)) using 1 <;> ring
  have hprod := hp.mul he
  convert hprod using 1 <;>
    simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] <;> ring

/-- The differential operator d/dw - m acts on the j-frequency term
by the polynomial coefficient transformation `expFrequencyStep`. -/
theorem deriv_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z)) w
      - (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))
      = (expFrequencyStep j m p).eval w * Complex.exp ((j : ℂ) * w) := by
  have h := (hasDerivAt_expFrequency j m p w).deriv
  rw [h]
  ring

/-- The finite exponential-polynomial sum is differentiable, with derivative
obtained by differentiating each frequency term. -/
theorem deriv_expPolynomial_sum (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ =>
      ∑ j ∈ S, (p j).eval z * Complex.exp ((j : ℂ) * z)) w =
      ∑ j ∈ S,
        ((p j).derivative.eval w + (j : ℂ) * (p j).eval w) *
          Complex.exp ((j : ℂ) * w) := by
  have hsum := HasDerivAt.fun_sum
    (u := S) (fun j hj => hasDerivAt_expFrequency j 0 (p j) w)
  simpa [expFrequencyStep] using hsum.deriv

/-- The operator d/dw-m acts termwise on a finite exponential polynomial.
This is the finite-sum bridge needed for support elimination. -/
theorem deriv_sub_frequency_expPolynomial_sum (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (m : ℕ) (w : ℂ) :
    deriv (fun z : ℂ =>
      ∑ j ∈ S, (p j).eval z * Complex.exp ((j : ℂ) * z)) w
      - (m : ℂ) *
        (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) =
      ∑ j ∈ S,
        (expFrequencyStep j m (p j)).eval w *
          Complex.exp ((j : ℂ) * w) := by
  rw [deriv_expPolynomial_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-- The finite exponential-polynomial associated to a coefficient family
and finite frequency support. -/
def expPolynomial (S : Finset ℕ) (p : ℕ → Polynomial ℂ) : ℂ → ℂ :=
  fun w => ∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)

/-- The differential operator d/dw-m on complex-valued functions. -/
def expEliminationOperator (m : ℕ) (g : ℂ → ℂ) : ℂ → ℂ :=
  fun w => deriv g w - (m : ℂ) * g w

/-- One application of the differential operator corresponds exactly to
one coefficient transformation on every frequency in the finite support. -/
theorem expEliminationOperator_expPolynomial (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (m : ℕ) :
    expEliminationOperator m (expPolynomial S p) =
      expPolynomial S (fun j => expFrequencyStep j m (p j)) := by
  funext w
  exact deriv_sub_frequency_expPolynomial_sum S p m w

/-- Iterating the analytic elimination operator corresponds to iterating
the coefficient transformation, with the same finite support. -/
theorem iterate_expEliminationOperator_expPolynomial
    (S : Finset ℕ) (p : ℕ → Polynomial ℂ) (m r : ℕ) :
    (expEliminationOperator m)^[r] (expPolynomial S p) =
      expPolynomial S ((fun q j => expFrequencyStep j m (q j))^[r] p) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih,
        expEliminationOperator_expPolynomial]

/-- At the top frequency, iterated coefficient elimination is iterated
ordinary polynomial differentiation. -/
theorem iterate_top_frequency (m r : ℕ) (p : Polynomial ℂ) :
    ((fun q : Polynomial ℂ => expFrequencyStep m m q)^[r]) p =
      (Polynomial.derivative^[r]) p := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', expFrequencyStep_top, ih]

/-- At every lower frequency, iterated coefficient elimination preserves
nonzeroness. -/
theorem iterate_lower_frequency_ne_zero
    {j m : ℕ} (hjm : j < m) (r : ℕ)
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ((fun q : Polynomial ℂ => expFrequencyStep j m q)^[r]) p ≠ 0 := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact expFrequencyStep_ne_zero hjm ih

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
