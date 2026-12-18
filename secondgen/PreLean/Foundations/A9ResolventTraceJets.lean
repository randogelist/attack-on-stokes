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

/-- An algebra-valued two-sided inverse family for z - A. -/
def IsResolventFamily
    {A : Type*} [NormedAlgebra ℂ A]
    (op : A) (R : ℂ → A) : Prop :=
  ∀ z, R z * (z • (1 : A) - op) = 1 ∧
       (z • (1 : A) - op) * R z = 1

/-- The first derivative law obtained from the resolvent identity. -/
def FirstResolventDerivativeLaw
    {A : Type*} [NormedAlgebra ℂ A] (R : ℂ → A) : Prop :=
  ∀ z, HasDerivAt R (-(R z * R z)) z

/-- The m-th resolvent jet law. -/
def ResolventJetLaw
    {A : Type*} [NormedAlgebra ℂ A] (R : ℂ → A) : Prop :=
  ∀ m z,
    iteratedDeriv m R z =
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ)) •
        (R z) ^ (m + 1)

/-- Spectral inverse-power summability required for a normal
discrete-spectrum resolvent power to be trace-class. The majorant b
is uniform on the compact set K. -/
structure SpectralPowerSummability (λ : ℕ → ℂ) (q : ℕ) where
  q_ge_two : 2 ≤ q
  majorant : ∀ K : Set ℂ, IsCompact K →
    ∀ b : ℕ → ℝ,
      Summable b →
      (∀ z ∈ K, ∀ n,
        ‖(z - λ n)⁻¹‖ ^ q ≤ b n) →
      True

end Secondgen.Foundations.A9
