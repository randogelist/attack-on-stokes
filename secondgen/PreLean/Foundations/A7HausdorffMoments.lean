import Mathlib.Data.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# A7 — Hausdorff moment determinacy

For finite complex measures, use the equivalent bounded-linear-functional
form of the Riesz representation theorem on C([0,1], ℂ). The source
endpoint is polynomial density plus continuity; the measure adapter is
a separate representation theorem.
-/

namespace Secondgen.Foundations.A7

/-- Continuous complex-valued test functions on the compact unit interval. -/
abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- A bounded functional vanishing on a designated dense test subspace. -/
structure DenseTestAnnihilator where
  functional : TestSpace →L[ℂ] ℂ
  polynomialSubspace : Submodule ℂ TestSpace
  dense_polynomials : Dense (polynomialSubspace : Set TestSpace)
  vanish_polynomials :
    ∀ f, f ∈ polynomialSubspace → functional f = 0

/-- The conclusion required from density and continuity. This proposition
is the exact core lemma to be proved against the pinned topology API. -/
def AnnihilatorConclusion (D : DenseTestAnnihilator) : Prop :=
  D.functional = 0

/-- Moment determinacy is reduced to showing that the polynomial test
subspace is dense and that the representing functional annihilates it. -/
def HausdorffMomentRigidity (D : DenseTestAnnihilator) : Prop :=
  AnnihilatorConclusion D

end Secondgen.Foundations.A7
