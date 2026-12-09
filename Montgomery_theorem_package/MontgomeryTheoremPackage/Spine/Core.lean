import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Montgomery spine core

Definitions shared by the frozen AX interfaces, the A-Tierable WA interfaces,
and the final conditional receiver.
-/

namespace MontgomeryTheoremPackage

noncomputable section

/-- A real prime-counting profile, intended to be `psi`. -/
abbrev PrimeCountingProfile := ℝ → ℝ

/-- The denominator in the sharp Montgomery normalization. -/
def tripleLogScale (x : ℝ) : ℝ :=
  Real.sqrt x * (Real.log (Real.log (Real.log x))) ^ 2

/-- The normalized prime-number-theorem error attached to a profile. -/
def normalizedPrimeError (ψ : PrimeCountingProfile) (x : ℝ) : ℝ :=
  (ψ x - x) / tripleLogScale x

/-- The conjectural sharp extremal constant. -/
def montgomeryConstant : ℝ :=
  1 / (2 * Real.pi)

/-- Eventually, `f` lies below `a` up to every positive error. -/
def EventuallyLEAtTop (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → f x ≤ a + ε

/-- Eventually, `f` lies above `a` up to every positive error. -/
def EventuallyGEAtTop (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → a - ε ≤ f x

/-- Cofinally, `f` reaches at least `a` up to every positive error. -/
def CofinallyGEAtTop (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ a - ε ≤ f x

/-- Cofinally, `f` reaches at most `a` up to every positive error. -/
def CofinallyLEAtTop (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ f x ≤ a + ε

/-- Epsilon/cofinal formulation of `limsup f = a`. -/
def HasLimsupValue (f : ℝ → ℝ) (a : ℝ) : Prop :=
  EventuallyLEAtTop f a ∧ CofinallyGEAtTop f a

/-- Epsilon/cofinal formulation of `liminf f = a`. -/
def HasLiminfValue (f : ℝ → ℝ) (a : ℝ) : Prop :=
  EventuallyGEAtTop f a ∧ CofinallyLEAtTop f a

/-- The ordinary sharp two-sided Montgomery maximal-PNT law. -/
def MontgomeryMaximalPNT (ψ : PrimeCountingProfile) : Prop :=
  HasLimsupValue (normalizedPrimeError ψ) montgomeryConstant ∧
    HasLiminfValue (normalizedPrimeError ψ) (-montgomeryConstant)

end

end MontgomeryTheoremPackage
