import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E0_Objects.MMObjects
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E1_Sections.MMSections
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E2_WindowMass.MMWindowMass
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E3_WindowRoute.MMWindowRoute
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E4_ActionRoute.MMActionRoute
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E5_Frontier.MMFrontier
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.MMExceptions

/-! # Conditional closure of the seven Strong Measureman endpoints

Each node is a proof parameter. The arrows into a node record which earlier
results it may use. A single law is fixed for each dimension and domain.
-/

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace StrongMeasureman.AllDimensions

namespace Conditional

abbrev MassTransfer {D : Type} [MeasurableSpace D] (μ : Measure D) : Prop :=
  ∀ {W A : Set D}, μ W = 1 → μ (W \ A) = 0 → μ A = 1

abbrev Exhaustion (D : Type) : Prop :=
  ∀ (W : Windows.{0,0} D) (c : Cost W) (m : ℕ), (⋃ k, finiteTraces W c m k) = W.admitted m

abbrev WindowMass {D : Type} [MeasurableSpace D] (μ : Measure D) : Prop :=
  ∀ (W : Windows.{0,0} D) (c : Cost W), (∀ m k, MeasurableSet (finiteTraces W c m k)) →
    μ (⋂ m, W.admitted m) = ⨅ m, ⨆ k, μ (finiteTraces W c m k)

abbrev RouteStep {D : Type} [MeasurableSpace D] (μ : Measure D) (M : Model D)
    (route : Prop) : Prop :=
  MeasurableSet M.admitted → M.admitted ⊆ M.regular → route → FrontierAt μ M

end Conditional

open Conditional

variable (D : Case → Type) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, Viscosity → Model (D i))

/-- E1 feeds E2. E3 uses E0 and E2, E4 uses E0, and E5 joins the two routes.
E6 yields the two null exceptions separately for each case and viscosity. -/
theorem conditionalClosureOfNodes
    (e0 : ∀ i, MassTransfer (μ i))
    (e1 : ∀ i, Exhaustion (D i))
    (e2 : ∀ i, Exhaustion (D i) → WindowMass (μ i))
    (e3 : ∀ i ν, MassTransfer (μ i) → WindowMass (μ i) →
      RouteStep (μ i) (M i ν) (WindowRoute (μ i) (M i ν)))
    (e4 : ∀ i ν, MassTransfer (μ i) →
      RouteStep (μ i) (M i ν) (ActionRoute (μ i) (M i ν)))
    (e5 : (∀ i ν, WindowRoute (μ i) (M i ν) → FrontierAt (μ i) (M i ν)) →
      (∀ i ν, ActionRoute (μ i) (M i ν) → FrontierAt (μ i) (M i ν)) →
      (∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) → FrontierSchema D μ M)
    (e6 : ∀ i ν, FrontierAt (μ i) (M i ν) →
      (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0)
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (hr : ∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    FrontierSchema D μ M ∧ ∀ i ν,
      (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 :=
  ConditionalCore.closureOfNodes e0 e1 e2 e3 e4 e5 e6 hA hs hr

/-- Instantiate the seven hypotheses with the imported endpoints. Their existing
proofs already include their predecessor lemmas. The model-specific premises
are supplied by the caller. -/
theorem conditionalClosureOfRoutes [∀ i, IsProbabilityMeasure (μ i)]
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (hr : ∀ i ν, WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    FrontierSchema D μ M ∧ ∀ i ν,
      (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 :=
  conditionalClosureOfNodes D μ M
    (fun i {_ _} hfull hgap => full_of_null_gap (μ i) hfull hgap)
    (fun _ => finiteTraces_exhaust)
    (fun i _ => window_mass (μ i))
    (fun i ν _ _ => frontier_of_windows (μ i) (M i ν))
    (fun i ν _ => frontier_of_actions (μ i) (M i ν))
    (fun _ _ => MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes D μ M hA hs)
    (fun i ν => sparse_exceptions (μ i) (M i ν)) hA hs hr

end StrongMeasureman.AllDimensions
