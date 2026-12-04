import BTierLeanTreeMirror.MMSM.Windows
import BTierLeanTreeMirror.MMSM.Actions

/-!
# Final per-cell and all-dimensional MMSM assembly

This module is the manually merged replacement for the duplicated E5, E6 and
ConditionalClosure layers.  A single fixed law is indexed only by dimension
and domain.  The proof route may vary with dimension, domain and viscosity.
-/

open MeasureTheory Set
set_option autoImplicit false

namespace BTierLeanTreeMirror.MMSM

universe u

variable (D : Case → Type u) [∀ i, MeasurableSpace (D i)]
variable (μ : ∀ i, Measure (D i))
variable (M : ∀ i, RealViscosity → Model (D i))

/-- One fixed probability law per dimension/domain cell, followed by every
positive viscosity in that cell. -/
def FrontierSchema : Prop :=
  ∀ (i : Case) (ν : RealViscosity), FrontierAt (μ i) (M i ν)

/-- Select either the finite-window route or the fixed-law action route for
each quantified cell. -/
theorem all_dimensions_of_routes
    [∀ i, IsProbabilityMeasure (μ i)]
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (hr : ∀ i ν,
      WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    FrontierSchema D μ M := by
  intro i ν
  exact (hr i ν).elim
    (frontier_of_windows (μ i) (M i ν) (hA i ν) (hs i ν))
    (frontier_of_actions (μ i) (M i ν) (hA i ν) (hs i ν))

/-- The final merged B-Tier closure also exposes the two null exceptional sets
for every cell.  Their emptiness is not asserted. -/
theorem all_dimensions_with_exceptions
    [∀ i, IsProbabilityMeasure (μ i)]
    (hA : ∀ i ν, MeasurableSet (M i ν).admitted)
    (hs : ∀ i ν, (M i ν).admitted ⊆ (M i ν).regular)
    (hr : ∀ i ν,
      WindowRoute (μ i) (M i ν) ∨ ActionRoute (μ i) (M i ν)) :
    FrontierSchema D μ M ∧
      ∀ i ν,
        (μ i) (M i ν).regularᶜ = 0 ∧
        (μ i) ((M i ν).regular \ (M i ν).admitted) = 0 := by
  have hall : FrontierSchema D μ M :=
    all_dimensions_of_routes D μ M hA hs hr
  exact ⟨hall, fun i ν => frontier_null_exceptions (μ i) (M i ν) (hall i ν)⟩

end BTierLeanTreeMirror.MMSM
