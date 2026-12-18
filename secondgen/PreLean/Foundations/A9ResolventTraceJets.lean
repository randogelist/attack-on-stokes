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

/-- The first resolvent derivative law for a function into a normed
algebra. This is the local identity to be iterated. -/
def FirstResolventDerivativeLaw
    {A : Type*} [NormedRing A] (R : ℝ → A) : Prop :=
  ∀ x, HasDerivAt R (-(R x * R x)) x

/-- The m-th resolvent jet law, stated as the reusable target. -/
def ResolventJetLaw
    {A : Type*} [NormedRing A] (R : ℝ → A) : Prop :=
  ∀ m x,
    iteratedDeriv m R x =
      ((-1 : ℝ) ^ m * (Nat.factorial m : ℝ)) •
        (R x) ^ (m + 1)

end Secondgen.Foundations.A9
