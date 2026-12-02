import COND_FEFF_B_OBSTRUCT

noncomputable section

open Set
open Fefferman Fefferman.ConcreteReal

namespace AnalyticFeffermanB

/--
Spatially analytic, divergence-free, unit-periodic initial data on the
three-dimensional torus, expressed through the pinned `realAnalysis` package.

In that package, `initialSmooth realAnalysis` is instantiated by
`ContDiff ℝ ⊤`; the outer top is Mathlib's analytic regularity tier.
-/
def SpatiallyAnalyticSigmaPeriodicInitial (u₀ : RInitial) : Prop :=
  admissibleInitial realAnalysis .periodic u₀

/-- Componentwise one-sided real analyticity in time at the initial boundary. -/
def TimeAnalyticAtZero (u : RVelocity) : Prop :=
  ∀ x : RSpace, ∀ i : Fin 3,
    AnalyticWithinAt ℝ (fun t : ℝ => u x t i) (Ici 0) 0

/--
Frozen public statement `ANALYTIC-FEFFERMAN_B`.

Every spatially analytic divergence-free periodic datum is required to possess
an unforced periodic global solution whose velocity is one-sided analytic in
time at `t = 0`.
-/
def ANALYTIC_FEFFERMAN_B : Prop :=
  ∀ ν : PositiveViscosity realAnalysis,
    ∀ u₀ : RInitial,
      SpatiallyAnalyticSigmaPeriodicInitial u₀ →
        ∃ s : Solution realAnalysis,
          globalSolution realAnalysis .periodic ν u₀ (zeroForce realAnalysis) s ∧
          TimeAnalyticAtZero s.velocity

/-- Every qualifying solution in the pinned analytic package has the explicit
one-sided time-analytic trace property. -/
theorem globalSolution_timeAnalyticAtZero
    {ν : PositiveViscosity realAnalysis}
    {u₀ : RInitial}
    {s : Solution realAnalysis}
    (hs : globalSolution realAnalysis .periodic ν u₀ (zeroForce realAnalysis) s) :
    TimeAnalyticAtZero s.velocity := by
  intro x i
  have hsm : vectorSmooth realAnalysis s.velocity := hs.2.2.2.2.1.1
  have hcomponent :
      ContDiffOn ℝ ⊤
        (fun z : RSpace × ℝ => s.velocity z.1 z.2 i)
        {z : RSpace × ℝ | 0 ≤ z.2} :=
    hsm i
  exact CondFeffB.analyticTimeTrace x hcomponent

/-- The frozen statement is extensionally the analytic periodic B-package
already encoded by the pinned repository semantics. -/
theorem ANALYTIC_FEFFERMAN_B_iff_repository_B :
    ANALYTIC_FEFFERMAN_B ↔ Fefferman.B realAnalysis := by
  constructor
  · intro h ν u₀ hu₀
    obtain ⟨s, hs, _⟩ := h ν u₀ hu₀
    exact ⟨s, hs⟩
  · intro h ν u₀ hu₀
    obtain ⟨s, hs⟩ := h ν u₀ hu₀
    exact ⟨s, hs, globalSolution_timeAnalyticAtZero hs⟩

/-- The periodic shear datum is a spatially analytic sigma datum on `T³`. -/
theorem shearDatum_spatiallyAnalytic_sigma_periodic :
    SpatiallyAnalyticSigmaPeriodicInitial CondFeffB.shearDatum :=
  CondFeffB.shearDatum_admissible

/-- Every positive viscosity yields the same initial-time analytic obstruction. -/
theorem shearTrace_not_timeAnalyticAtZero
    (ν : PositiveViscosity realAnalysis) :
    ¬ AnalyticWithinAt ℝ
        (fun t : ℝ => CondFeffB.shearProfile ν.val t 0)
        (Ici 0) 0 :=
  CondFeffB.shearTrace_not_analytic ν.property

/-- Explicit counterexample witness under the frozen statement. -/
theorem ANALYTIC_FEFFERMAN_B_COUNTEREXAMPLE :
    ∃ u₀ : RInitial,
      SpatiallyAnalyticSigmaPeriodicInitial u₀ ∧
      ∀ ν : PositiveViscosity realAnalysis,
        ¬ ∃ s : Solution realAnalysis,
            globalSolution realAnalysis .periodic ν u₀ (zeroForce realAnalysis) s ∧
            TimeAnalyticAtZero s.velocity := by
  refine ⟨CondFeffB.shearDatum,
    shearDatum_spatiallyAnalytic_sigma_periodic, ?_⟩
  intro ν
  rintro ⟨s, hs, _⟩
  exact CondFeffB.shearDatum_no_periodic_witness ν ⟨s, hs⟩

/-- Frozen root: the analytic modification of periodic Fefferman B is false. -/
theorem ANALYTIC_FEFFERMAN_B_OBSTRUCT :
    ¬ ANALYTIC_FEFFERMAN_B := by
  intro h
  let ν : PositiveViscosity realAnalysis :=
    ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  obtain ⟨s, hs, _⟩ :=
    h ν CondFeffB.shearDatum shearDatum_spatiallyAnalytic_sigma_periodic
  exact CondFeffB.shearDatum_no_periodic_witness ν ⟨s, hs⟩

end AnalyticFeffermanB
