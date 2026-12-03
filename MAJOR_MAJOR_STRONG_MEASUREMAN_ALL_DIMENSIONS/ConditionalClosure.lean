import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMObjects
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMSections
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMWindowMass
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMWindowRoute
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMActionRoute
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMFrontier
import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.MMExceptions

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
      (μ i) (M i ν).regularᶜ = 0 ∧ (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have frontier := e5
    (fun i ν => e3 i ν (e0 i) (e2 i (e1 i)) (hA i ν) (hs i ν))
    (fun i ν => e4 i ν (e0 i) (hA i ν) (hs i ν))
    hr
  exact ⟨frontier, fun i ν => e6 i ν (frontier i ν)⟩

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
