import Mathlib.Data.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# A7 — Hausdorff moment determinacy

This module isolates the continuous-functional core. A finite complex
measure is mapped to this functional by integration; that representation
and its uniqueness are separate Riesz-measure adapter obligations.
-/

namespace Secondgen.Foundations.A7

/-- Continuous complex-valued test functions on the compact unit interval. -/
abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- The continuous functional associated with integration against a
finite complex measure, after the measure adapter is supplied. -/
abbrev TestFunctional := TestSpace →L[ℂ] ℂ

/-- The moment-vanishing condition on a continuous test functional:
it annihilates every monomial restricted to [0,1]. -/
def VanishesOnMonomials (L : TestFunctional) : Prop :=
  ∀ n : ℕ, L (⟨fun x => (x : ℂ) ^ n, continuousOn_id.pow n⟩) = 0

/-- The exact density consequence required for Hausdorff determinacy. -/
def AnnihilatesAllTests (L : TestFunctional) : Prop :=
  ∀ f : TestSpace, L f = 0

/-- Polynomial density plus continuity is the core rigidity implication.
The proof is intentionally left as a named source obligation until the
pinned continuous-map density API is checked. -/
def HausdorffMomentCore (L : TestFunctional) : Prop :=
  VanishesOnMonomials L → AnnihilatesAllTests L

end Secondgen.Foundations.A7
