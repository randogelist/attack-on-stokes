import PAdmissionOZI.Spine.Interfaces
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
Concrete finite-polynomial carrier for the odd-zeta value specialization.

The prime-series map remains an explicit parameter. This module installs
the actual finite rational-polynomial evaluation at the real odd zeta
values, but does not yet define or prove the KINGS prime Dirichlet series.
-/

noncomputable section

namespace PAdmissionOZI

abbrev OddZetaPoly := MvPolynomial ℕ ℚ

/-- The real odd-zeta value, defined as the real part of the standard
    complex Riemann zeta value at the real argument 2k+3. -/
def oddZetaReal (k : ℕ) : ℝ :=
  (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).re

/-- The standard zeta value at an odd integer is real. -/
theorem oddZeta_im_eq_zero (k : ℕ) :
    (riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ)).im = 0 := by
  apply riemannZeta_im_eq_zero_of_one_lt
  norm_num

/-- The complex zeta value is the cast of the real value used by the
    polynomial evaluation map. -/
theorem oddZeta_eq_realCast (k : ℕ) :
    riemannZeta ((2 * (k : ℝ) + 3 : ℝ) : ℂ) =
      (oddZetaReal k : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa [oddZetaReal] using oddZeta_im_eq_zero k

/-- The finite rational-polynomial evaluation map on all odd-zeta values. -/
def oddZetaEval : OddZetaPoly →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval oddZetaReal

/-- A polynomial is nonconstant when its support contains a nonzero
    exponent vector. This is the exact finite-support notion needed by
    the polynomial KINGS quantifier. -/
def HasPositiveDegree (p : OddZetaPoly) : Prop :=
  ∃ m ∈ p.support, m ≠ 0

/-- The carrier of finite nonconstant rational-polynomial observables. -/
abbrev OddZetaObservable :=
  {p : OddZetaPoly // HasPositiveDegree p}

/-- Evaluation of a finite polynomial observable at
    ζ(3), ζ(5), ζ(7), ... . -/
def observableValue (p : OddZetaObservable) : ℝ :=
  oddZetaEval p.1

/-- Concrete value-only observable system, parameterized only by the
    twisted logarithmic derivative. The remaining analytic task is to
    instantiate this parameter with the actual KINGS prime series. -/
def oddZetaObservableSystem
    (P : OddZetaObservable → ℕ → ℂ → ℂ)
    (D : OddZetaObservable → ℕ → ℝ → ℂ) :
    ObservableSystem where
  Observable := OddZetaObservable
  value := observableValue
  Nonconstant := fun _ => True
  Algebraic := IsAlgebraic ℚ
  zero_algebraic := isAlgebraic_zero
  twistedProduct := P
  twistedLogDerivative := D

/-- The concrete value-only OZI target: no nonconstant finite rational
    polynomial vanishes on the odd-zeta value sequence. -/
def OddZetaValueOZI : Prop :=
  ∀ p : OddZetaPoly, HasPositiveDegree p →
    oddZetaEval p ≠ 0

theorem oddZetaValueOZI_iff_systemOZI
    (D : OddZetaObservable → ℕ → ℝ → ℂ) :
    OddZetaValueOZI ↔ OZI (oddZetaObservableSystem D) := by
  rfl

end PAdmissionOZI
