import Mathlib.Data.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

/-!
# A7 — Hausdorff moment determinacy

This module isolates the continuous-functional core. A finite complex
measure is mapped to this functional by integration; that representation
and its uniqueness are separate Riesz-measure adapter obligations.
-/

namespace Secondgen.Foundations.A7

abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)
abbrev TestFunctional := TestSpace →L[ℂ] ℂ

/-- The n-th monomial, restricted to the compact unit interval. -/
def monomial (n : ℕ) : TestSpace :=
  ⟨fun x => (x : ℂ) ^ n, by fun_prop⟩

/-- Moment-vanishing condition on a continuous test functional. -/
def VanishesOnMonomials (L : TestFunctional) : Prop :=
  ∀ n : ℕ, L (monomial n) = 0

/-- The conclusion required from polynomial density and continuity. -/
def AnnihilatesAllTests (L : TestFunctional) : Prop :=
  ∀ f : TestSpace, L f = 0

/-- Exact core implication for Hausdorff moment determinacy. -/
def HausdorffMomentCore (L : TestFunctional) : Prop :=
  VanishesOnMonomials L → AnnihilatesAllTests L

end Secondgen.Foundations.A7
