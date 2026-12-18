import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# A2 — Complete exponential Bell polynomial recurrence

The recurrence is total and structurally indexed by n. The canonical
sequence should be constructed by recursion and proved unique. The
analytic jet formula requires a local logarithm (or a supplied analytic
logarithm g with f = exp ∘ g on the neighborhood).
-/

noncomputable section
open scoped BigOperators

namespace Secondgen.Foundations.A2

def bellStep (B : ℕ → MvPolynomial ℕ ℚ) (n : ℕ) :
    MvPolynomial ℕ ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    MvPolynomial.C (Nat.choose n j : ℚ) *
      B (n - j) * MvPolynomial.X (j + 1)

def SatisfiesBellRecurrence (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  B 0 = 1 ∧ ∀ n, B (n + 1) = bellStep B n

structure BellSequence where
  value : ℕ → MvPolynomial ℕ ℚ
  recurrence : SatisfiesBellRecurrence value

def BellRecurrenceUnique : Prop :=
  ∀ B C : ℕ → MvPolynomial ℕ ℚ,
    SatisfiesBellRecurrence B →
    SatisfiesBellRecurrence C →
    ∀ n, B n = C n

/-- Compatibility of supplied coordinates with an analytic logarithm g:
u j is the (j+1)-st derivative of g. -/
def LogJetCompatibility
    (g : ℂ → ℂ) (u : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ j, iteratedDeriv (j + 1) g z = u j

/-- Local logarithm chart: f = exp(g) on an open neighborhood of z. -/
def LocalLogChart (f g : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∀ w ∈ U, f w = Complex.exp (g w)

/-- Analytic Bell jet target with the variable convention X_(j+1) ↦ u j. -/
def AnalyticBellJetTarget
    (f g : ℂ → ℂ) (u : ℕ → ℂ) (B : ℕ → MvPolynomial ℕ ℚ) : Prop :=
  ∀ z, LocalLogChart f g z →
    LogJetCompatibility g u z →
    ∀ m,
      iteratedDeriv m f z =
        f z * MvPolynomial.eval₂ (algebraMap ℚ ℂ)
          (fun i => if i = 0 then 0 else u (i - 1)) (B m)

end Secondgen.Foundations.A2
