import Spine.Bridges.GGHFrechetHilbertCompletion.Reduced.main
import Spine.Bridges.SobolevChart

/-!
Apply the topological result once at an abstract Sobolev level.
A concrete model need only identify its smooth core and strict readouts.
-/
namespace AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced

open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem level_completion {A B X W : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : SobolevChart.Level A B X) (S : Set A) (ρ : W → A)
    (hd : Dense S) (hr : ∀ a ∈ S, a ∈ p.admitted ↔ ∃ w, ρ w = a) :
    (closure (p.sectionMap '' smoothTraces S ρ) = p.sectionMap '' p.admitted ∧
      IsComplete (p.sectionMap '' p.admitted)) ∧
    ∀ a ∈ p.admitted, closure (p.response a '' S) = range (p.response a) ∧
      IsClosed (range (p.response a)) := by
  have hU : ContinuousOn p.sectionMap p.admitted := fun _ ha =>
    (p.localSection ha).2.2.continuousAt.continuousWithinAt
  have hF : Continuous p.graph :=
    continuous_iff_continuousAt.mpr fun u => (p.derivGraph u).continuousAt
  have read : ∀ a ∈ p.admitted, p.trace (p.sectionMap a) = a := fun a ha =>
    (PhysicalGraph.exactHit p.S p.B (u := p.sectionMap a) (a := a) (p.hit ha)).1
  exact main p.admitted S ρ p.sectionMap (fun a h => p.response a h)
    p.graph p.heat p.trace p.openAdmitted hd hr hU hF
    p.heat.continuous p.trace.continuous p.injective (fun _ ha => p.hit ha)
    (fun u _ hu => ⟨u, hu⟩) read
    (fun a _ => (p.response a).continuous) (fun a _ => p.trace_response a)

end AttackOnStokes.Bridges.GGHFrechetHilbertCompletion.Reduced
