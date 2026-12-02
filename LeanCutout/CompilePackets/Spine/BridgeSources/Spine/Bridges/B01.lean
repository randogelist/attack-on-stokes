import Spine.Bridges.Prelude
import GGH

/-! # B01 · Native graph calibration

Implementation brief: Spine/bridges/B01.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B01

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- Safe-order calibration at one physical domain, viscosity and horizon. -/
def conclusion {A Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (ν : ℝ) (trace : X → A) (dt stokes : X → Z) (B : X → X → Z)
    (join : A → Z → Y) (strong : A → X → Prop) : Prop :=
  let N := nativeGraph ν trace dt stokes B join
  ContDiff ℝ 2 N ∧
    (∀ a u, N u = nativeTarget join a ↔ trace u = a ∧ strong a u) ∧
    (∀ a u v, N u = nativeTarget join a → N v = nativeTarget join a → u = v)

/-- A supplied hit gives existence at that datum and uniqueness among native velocities. -/
theorem uniqueStrong_of_hit {A Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (ν : ℝ) (trace : X → A) (dt stokes : X → Z) (B : X → X → Z)
    (join : A → Z → Y) (strong : A → X → Prop)
    (calibrated : conclusion ν trace dt stokes B join strong)
    {a : A} {u : X} (hit : nativeGraph ν trace dt stokes B join u = nativeTarget join a) :
    ∃! v, trace v = a ∧ strong a v := by
  obtain ⟨_, readout, unique⟩ := calibrated
  exact ⟨u, (readout a u).mp hit, fun v hv => unique a v u ((readout a v).mpr hv) hit⟩

end

end AttackOnStokes.Bridges.B01
