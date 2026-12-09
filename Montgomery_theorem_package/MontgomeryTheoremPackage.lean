import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Montgomery maximal-PNT conditional receiver

This module formalizes the ordinary Montgomery extremal law in an explicit
`epsilon + cofinal recurrence` normal form.  It proves only the logical receiver:
accepted `AX_` hypotheses and A-Tierable `WA_` boundary/recurrence inputs imply
the displayed Montgomery law.  It does not prove the open analytic inputs.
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

/-- A-Tierable work assumption supplying both global boundary inequalities. -/
def WA_MONTGOMERY_UNIFORM_BOUNDARY (ψ : PrimeCountingProfile) : Prop :=
  EventuallyLEAtTop (normalizedPrimeError ψ) montgomeryConstant ∧
    EventuallyGEAtTop (normalizedPrimeError ψ) (-montgomeryConstant)

/-- A-Tierable work assumption supplying positive cofinal extrema. -/
def WA_MONTGOMERY_POSITIVE_RECURRENCE (ψ : PrimeCountingProfile) : Prop :=
  CofinallyGEAtTop (normalizedPrimeError ψ) montgomeryConstant

/-- A-Tierable work assumption supplying negative cofinal extrema. -/
def WA_MONTGOMERY_NEGATIVE_RECURRENCE (ψ : PrimeCountingProfile) : Prop :=
  CofinallyLEAtTop (normalizedPrimeError ψ) (-montgomeryConstant)

/-- Exact AX/WA normal form for the ordinary Montgomery declaration. -/
theorem montgomery_ax_wa_normal_form (ψ : PrimeCountingProfile) :
    MontgomeryMaximalPNT ψ ↔
      WA_MONTGOMERY_UNIFORM_BOUNDARY ψ ∧
        WA_MONTGOMERY_POSITIVE_RECURRENCE ψ ∧
          WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ := by
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  · intro h
    exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

/--
The conditional Montgomery declaration.

`AX_AHVRPNT` and `AX_RH` are carried explicitly in the theorem signature as the
frozen project hypotheses.  The remaining mathematical content is isolated in
three `WA_` inputs.  The proof is the exact logical assembly of those inputs.
-/
theorem MONTGOMERY_MAXIMAL_PNT
    {AX_AHVRPNT AX_RH : Prop}
    (_hAHVRPNT : AX_AHVRPNT)
    (_hRH : AX_RH)
    {ψ : PrimeCountingProfile}
    (hBoundary : WA_MONTGOMERY_UNIFORM_BOUNDARY ψ)
    (hPositive : WA_MONTGOMERY_POSITIVE_RECURRENCE ψ)
    (hNegative : WA_MONTGOMERY_NEGATIVE_RECURRENCE ψ) :
    MontgomeryMaximalPNT ψ :=
  (montgomery_ax_wa_normal_form ψ).2
    ⟨hBoundary, ⟨hPositive, hNegative⟩⟩

end

end MontgomeryTheoremPackage
