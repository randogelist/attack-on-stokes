import Spine.Statement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Ring.Units
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Prod
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/- Independent native check. The upstream module uses type_of% on the matching
statement in place of Goal. See LICENSE-OMA and NOTICE-OMA. -/

namespace OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

/-- The first positive eigenvalue is minimized by an antipodal pair.
Equality determines the boundary set up to rotation and null sets. -/
def H1 : Prop :=
  ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E : Set ℝ,
    (E ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2 * Real.pi * t)) →
    steklovEig 1 (symArcs t 2) ≤ steklovEig 1 E ∧
    (steklovEig 1 E = steklovEig 1 (symArcs t 2) →
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0)

/-- Transfer the sharp first-index comparison to odd indices. At
the scaled first eigenvalue the indicated Fourier moment saturates. -/
def H2 : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ E : Set ℝ,
    (E ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet E ∧
      volume E = ENNReal.ofReal (2 * Real.pi * t)) →
    steklovEig 1 E ≤ steklovEig 1 (symArcs t 2) →
    steklovEig 1 E = steklovEig 1 (symArcs t 2) ∧
      ∃ β : ℝ, volume (E \ rotSet β (symArcs t 2)) = 0 ∧
        volume (rotSet β (symArcs t 2) \ E) = 0) →
  ∀ k r : ℕ, 3 ≤ k → Odd k → k + 1 = 2 * r →
    ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      steklovEig k (symArcs α (k + 1)) = (r : ℝ) * steklovEig 1 (symArcs α 2) ∧
      ∀ Γ : Set ℝ, (Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ MeasurableSet Γ ∧
        volume Γ = ENNReal.ofReal (2 * Real.pi * α)) →
        (r : ℝ) * steklovEig 1 (symArcs α 2) ≤ steklovEig k Γ ∧
        (steklovEig k Γ = (r : ℝ) * steklovEig 1 (symArcs α 2) →
          ∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
            ∫ x in Γ, Real.cos (((k + 1 : ℕ) : ℝ) * (x - ϕ)))

/-- Rigidity at a maximal Fourier moment, for every positive frequency. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ Γ : Set ℝ,
    Γ ⊆ Set.Ico (0 : ℝ) (2 * Real.pi) → MeasurableSet Γ →
    volume Γ = ENNReal.ofReal (2 * Real.pi * α) →
    (∃ ϕ : ℝ, 2 * Real.sin (Real.pi * α) ≤
      ∫ x in Γ, Real.cos ((m : ℝ) * (x - ϕ))) →
    ∃ ϕ : ℝ, volume (Γ \ rotSet ϕ (symArcs α m)) = 0 ∧
      volume (rotSet ϕ (symArcs α m) \ Γ) = 0

theorem main : H1 → H2 → H3 → OMA.S_disk_minimization_conjecture_odd_stecklov_neumann.Goal := by
  intro first liftOdd rigid k hk ho α ha hb Γ hs hm hv
  obtain ⟨r, hr⟩ := ho.add_one
  rw [← two_mul] at hr
  have transfer := liftOdd (fun t ht E hE he => by
    obtain ⟨lo, eq⟩ := first t ht E hE
    exact ⟨le_antisymm he lo, eq (le_antisymm he lo)⟩)
  obtain ⟨scale, bound⟩ := transfer k r hk ho hr α ⟨ha, hb⟩
  obtain ⟨lo, moment⟩ := bound Γ ⟨hs, hm, hv⟩
  exact ⟨scale.le.trans lo, fun he => rigid (k + 1) (Nat.succ_pos k) α
    ⟨ha, hb⟩ Γ hs hm hv (moment (he.trans scale))⟩

end OMA.R_disk_minimization_conjecture_odd_stecklov_neumann_R1
