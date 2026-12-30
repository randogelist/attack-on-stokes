import Spine.Bridges.GGHFrechetHilbertCompletion.Spine.Completion

/-!
The periodic half-line solution image and its critical tangent fibres.
Closure in the ambient Stokes graph uses the chord metric. The finite-action
results in the imported module retain their explicit hypotheses.
-/

namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion

open Set O4PeriodicHalfLine O4PeriodicPhysicalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 3200000

/-- In dimension q+2, solutions at smooth strict readouts are dense in the
complete admitted solution image. At each admitted datum the smooth tangent
directions are dense in the closed critical tangent range. -/
theorem main (q : ℕ) {ν : ℝ} (hν : 0 < ν) :
    let U := O4PeriodicAtlas.chart q hν
    let D := O4PeriodicAtlas.admitted q hν
    let J := O4PeriodicAtlas.tangent q hν
    (closure (U '' smoothReadouts q hν) = U '' D ∧ IsComplete (U '' D)) ∧
    ∀ a ∈ D, closure (J a '' {h : V q | smoothData q h}) = range (J a) ∧
      IsClosed (range (J a)) := by
  exact ⟨periodic_completion q hν, fun a _ =>
    O4PeriodicAtlas.tangent_range q hν a _ (smoothData_dense q)⟩

end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion
