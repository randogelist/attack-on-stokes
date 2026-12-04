import BTierLeanTreeMirror.MMSM.Native
import BTierLeanTreeMirror.MMSM.Windows
import BTierLeanTreeMirror.MMSM.Actions

/-!
# Final MMSM assembly

Each dimension/domain cell has one fixed probability law.  For every positive
viscosity, the native spine supplies sound exact readout and either the window
route or the fixed-law action route supplies probability-one coverage.
-/

open MeasureTheory Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model.{u,v} (D i))

/-- The all-dimensional, both-domain MMSM proposition. -/
def MMSM : Prop :=
  ∀ (i : Case) (ν : RealViscosity), FrontierAt (μ i) (M i ν)

/-- Close every quantified cell from the native spine and one selected route. -/
theorem MMSM_of_routes
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν,
      WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    MMSM D μ M := by
  intro i ν
  have hs : (M i ν).admitted ⊆ (M i ν).regular :=
    (native i ν).soundness
  rcases route i ν with hw | ha
  · exact frontier_of_windows (μ i) (M i ν) (hA i ν) hs hw
  · exact frontier_of_actions (μ i) (M i ν) (hA i ν) hs ha

/-- The same assembly exposes the two null exceptional sets separately. -/
theorem MMSM_with_exceptions
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν,
      WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    MMSM D μ M ∧
      ∀ i ν,
        (μ i) (M i ν).regularᶜ = 0 ∧
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have hall : MMSM D μ M := MMSM_of_routes D μ M native hA route
  exact ⟨hall, fun i ν => frontier_null_exceptions (μ i) (M i ν) (hall i ν)⟩

end BTierLeanTreeMirror.MMSM
