import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.Basic

/-!
# A9 — Resolvent derivative and trace-class hierarchy

The general algebra-valued resolvent jet is separated from the
normal-discrete-spectrum trace-class specialization. The resolvent
identity is only used on an open subset of the resolvent set.
-/

namespace Secondgen.Foundations.A9

def resolventPower (m : ℕ) : ℕ := m + 1
def resolventFactor (m : ℕ) : ℕ := Nat.factorial m

def IsResolventFamily
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (op : A) (R : ℂ → A) : Prop :=
  IsOpen U ∧
  ∀ z ∈ U, R z * (z • (1 : A) - op) = 1 ∧
           (z • (1 : A) - op) * R z = 1

def FirstResolventDerivativeLaw
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ z ∈ U, HasDerivAt R (-(R z * R z)) z

def ResolventJetLaw
    {A : Type*} [SeminormedRing A] [NormedAlgebra ℂ A]
    (U : Set ℂ) (R : ℂ → A) : Prop :=
  ∀ m z, z ∈ U →
    iteratedDeriv m R z =
      (((-1 : ℂ) ^ m) * (Nat.factorial m : ℂ)) •
        (R z) ^ (m + 1)

structure SpectralPowerSummability (eigenvalue : ℕ → ℂ) (q : ℕ) where
  q_ge_two : 2 ≤ q
  majorant : ∀ K : Set ℂ, IsCompact K →
    (∀ z ∈ K, ∀ n, z ≠ eigenvalue n) →
    ∃ b : ℕ → ℝ,
      Summable b ∧
      ∀ z ∈ K, ∀ n,
        ‖(z - eigenvalue n)⁻¹‖ ^ q ≤ b n

end Secondgen.Foundations.A9
