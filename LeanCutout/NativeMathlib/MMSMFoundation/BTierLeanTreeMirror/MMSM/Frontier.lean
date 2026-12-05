import BTierLeanTreeMirror.MMSM.Window
import BTierLeanTreeMirror.MMSM.Action
import BTierLeanTreeMirror.MMSM.PrefixTightness
import BTierLeanTreeMirror.MMSM.CappedTightness

/-!
# MMSM all-dimensional frontier endpoint

This module assembles one measurable native cell and one full-mass coverage
provider for every finite dimension, both registered domains, and every
positive viscosity.
-/

open MeasureTheory Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u v

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model.{u,v} (D i))

/-- MMSM in every finite dimension at least two, on both registered domains,
for every positive viscosity. -/
def MMSM : Prop :=
  ∀ (i : Case) (ν : RealViscosity), FrontierAt (μ i) (M i ν)

/-- Final B-Tier assembly from native soundness and one coverage provider per cell. -/
theorem MMSM_of_routes
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν, CoverageRoute (μ i) (M i ν)) :
    MMSM D μ M := by
  intro i ν
  exact ⟨hA i ν, NativeSpine.soundness (native i ν), route i ν⟩

/-- The same assembly exposes the physical and representation exceptions. -/
theorem MMSM_with_exceptions
    [∀ i, IsProbabilityMeasure (μ i)]
    (native : ∀ i ν, NativeSpine (M i ν))
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (route : ∀ i ν, CoverageRoute (μ i) (M i ν)) :
    MMSM D μ M ∧
      ∀ i ν,
        (μ i) (M i ν).regularᶜ = 0 ∧
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have hall : MMSM D μ M := MMSM_of_routes D μ M native hA route
  exact ⟨hall, fun i ν => frontier_null_exceptions (μ i) (M i ν) (hall i ν)⟩

end BTierLeanTreeMirror.MMSM
