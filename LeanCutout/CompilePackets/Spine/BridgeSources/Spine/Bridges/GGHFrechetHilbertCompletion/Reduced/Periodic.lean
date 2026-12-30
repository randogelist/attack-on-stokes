import Spine.Bridges.GGHFrechetHilbertCompletion.Reduced.Spine.Level
import Spine.Bridges.O4PeriodicPhysicalReference

/-!
Physical specialization, deliberately outside the reduced build.
The strict readout is unfolded here so this file does not depend on
the previous completion proof or its action comparisons.
-/

namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced

open Set O4PeriodicHalfLine O4PeriodicPhysicalData O4PeriodicPhysicalReference

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 3200000

abbrev PeriodicRep (q : ℕ) {ν : ℝ} (hν : 0 < ν) :=
  GGHRegularRepresentative (O4PeriodicGraph.product q hν)
    (O4PeriodicGraph.heat q) (O4PeriodicGraph.trace q)
    (smoothData q) (PhysicalReference q hν)

/-- Same periodic solution and tangent sets as the original entry point. -/
theorem periodic (q : ℕ) {ν : ℝ} (hν : 0 < ν) :
    let U := O4PeriodicAtlas.chart q hν
    let D := O4PeriodicAtlas.admitted q hν
    let J := O4PeriodicAtlas.tangent q hν
    let R := {a : V q | smoothData q a ∧ ∃ w : PeriodicRep q hν, w.readout = a}
    (closure (U '' R) = U '' D ∧ IsComplete (U '' D)) ∧
    ∀ a ∈ D, closure (J a '' {h : V q | smoothData q h}) = range (J a) ∧
      IsClosed (range (J a)) := by
  exact level_completion (O4PeriodicAtlas.level q hν) {a : V q | smoothData q a}
    (fun w : PeriodicRep q hν => w.readout) (smoothData_dense q)
    (fun a _ => GGH_PERIODIC_STRICT_PHYSICAL_REFERENCE_ADMISSION q hν a)

end
end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced
