import Mathlib.Data.Complex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-!
# A7 — Hausdorff moment determinacy

For finite complex measures, use the equivalent bounded-linear-functional
form of the Riesz representation theorem on C([0,1], ℂ). The source
endpoint is stated as density of the polynomial subalgebra plus
continuity; the measure adapter is a separate representation theorem.
-/

namespace Secondgen.Foundations.A7

/-- Abstract continuous-test-function carrier. -/
abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)

/-- A bounded functional vanishes on a designated dense test subspace. -/
structure DenseTestAnnihilator where
  functional : TestSpace →L[ℂ] ℂ
  polynomialSubspace : Submodule ℂ TestSpace
  dense_polynomials : Dense (polynomialSubspace : Set TestSpace)
  vanish_polynomials :
    ∀ f, f ∈ polynomialSubspace → functional f = 0

/-- A continuous functional vanishing on a dense subspace is zero.
This is the functional-analytic core of moment determinacy. -/
theorem annihilator_eq_zero (D : DenseTestAnnihilator) :
    D.functional = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  have hzero : ∀ g ∈ (D.polynomialSubspace : Set TestSpace),
      D.functional g = 0 := D.vanish_polynomials
  have hcont : Continuous D.functional := D.functional.continuous
  have hclosure :
      ∀ f ∈ closure (D.polynomialSubspace : Set TestSpace),
        D.functional f = 0 := by
    intro x hx
    have hmem : x ∈ closure (D.polynomialSubspace : Set TestSpace) := hx
    have hlim : x ∈ closure (D.polynomialSubspace : Set TestSpace) := hmem
    have hzero' : ∀ y ∈ (D.polynomialSubspace : Set TestSpace),
        D.functional y = 0 := hzero
    -- Continuity transports vanishing from the dense subspace to its closure.
    exact (isClosed_singleton.preimage hcont).2 (by
      apply closure_minimal
      · exact isClosed_singleton.preimage hcont
      · intro y hy
        exact hzero' y hy)
  exact hclosure f (D.dense_polynomials.closure_eq ▸ subset_closure f)

end Secondgen.Foundations.A7
