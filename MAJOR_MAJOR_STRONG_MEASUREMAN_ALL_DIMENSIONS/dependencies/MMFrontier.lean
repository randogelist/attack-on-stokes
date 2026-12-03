import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMWindowRoute
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.MMActionRoute

/-! B-Tier candidate · stage 5 · node 16 · uncompiled.
Conditional assembly for a family of probability spaces. A native application
must identify the data cores, prescribed full-support centered Gaussian laws,
ordinary NSE regularity and selected global GGH witnesses. This file does not
assert the frozen unconditional theorem.
-/

open MeasureTheory
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

variable (D : Case → Type) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i)) (M : ∀ i, Viscosity → Model (D i))

/-- A single law per case. Neither viscosity nor a budget indexes the law. -/
def FrontierSchema : Prop :=
  ∀ (i : Case) (ν : Viscosity), FrontierAt (μ i) (M i ν)

/-- The route may vary with dimension, domain and viscosity. -/
theorem MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes
    [∀ i, IsProbabilityMeasure (μ i)]
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (hr : ∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    FrontierSchema D μ M :=
  ConditionalCore.frontierOfRoutes
    (fun i ν => frontier_of_windows (μ i) (M i ν) (hA i ν) (hs i ν))
    (fun i ν => frontier_of_actions (μ i) (M i ν) (hA i ν) (hs i ν))
    hr

end StrongMeasureman.AllDimensions
