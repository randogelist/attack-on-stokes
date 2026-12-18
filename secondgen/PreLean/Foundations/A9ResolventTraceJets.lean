import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# A9 — Resolvent derivative and trace-class hierarchy

The general algebra-valued resolvent jet is separated from the
normal-discrete-spectrum trace-class specialization. The latter requires
local summability of spectral inverse powers.
-/

namespace Secondgen.Foundations.A9

/-- Exponent in the m-th resolvent derivative. -/
def resolventPower (m : ℕ) : ℕ := m + 1

/-- Factorial coefficient in the m-th resolvent derivative. -/
def resolventFactor (m : ℕ) : ℕ := Nat.factorial m

/-- The first resolvent derivative law for a function into a complex
normed algebra. This is the local identity to be iterated. -/
def FirstResolventDerivativeLaw
    {A : Type*} [NormedAlgebra ℂ A] (R : ℂ → A) : Prop :=
  ∀ z, HasDerivAt R (-(R z * R z)) z

/-- The m-th resolvent jet law, stated as the reusable target. -/
def ResolventJetLaw
    {A : Type*} [NormedAlgebra ℂ A] (R : ℂ → A) : Prop :=
  ∀ m z,
    iteratedDeriv m R z =
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ)) •
        (R z) ^ (m + 1)

/-- Spectral inverse-power summability required for a normal
discrete-spectrum resolvent power to be trace-class. -/
structure SpectralPowerSummability (λ : ℕ → ℂ) (q : ℕ) where
  q_ge_two : 2 ≤ q
  summableOnCompact :
    ∀ K : Set ℂ, IsCompact K →
      (∀ z ∈ K, ∀ n, z ≠ λ n) →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ z ∈ K,
          Summable (fun n => ‖z - λ n‖ ^ (-(q : ℤ))) 

end Secondgen.Foundations.A9
