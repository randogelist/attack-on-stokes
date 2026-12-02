import Spine.Bridges.Prelude
import Spine.M02.CriticalFixedPoint
import Spine.Bridges.B11

/-! # B12 · Strict critical response admission

Implementation brief: Spine/bridges/B12.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B12

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

def conclusion (Q : X →L[ℝ] X →L[ℝ] X) (R : X →L[ℝ] X) (v : X) (a : A)
    (E : A → X) (trace : X → A) (physical : X → Prop) (β : ℝ) : Prop :=
  let e := E a - criticalDuhamelGraph Q v
  (∀ b, R b - (Q v (R b) + Q (R b) v) = b) →
    (∀ h k, ‖R (Q h k)‖ ≤ β * ‖h‖ * ‖k‖) → StrictCriticalAdmission β ‖R e‖ →
    (∀ u, criticalDuhamelGraph Q u = E a → trace u = a ∧ physical u) →
    ∃ h, ‖h‖ ≤ 2 * ‖R e‖ ∧ h = R e + R (Q h h) ∧
      criticalDuhamelGraph Q (v + h) = E a ∧ trace (v + h) = a ∧ physical (v + h)

/-- The native fixed point gives both its norm bound and physical readout at the original datum. -/
theorem ofStrictResponse (Q : X →L[ℝ] X →L[ℝ] X) (R : X →L[ℝ] X) (v : X) (a : A)
    (E : A → X) (trace : X → A) (physical : X → Prop) (β : ℝ) :
    conclusion Q R v a E trace physical β := by
  let e := E a - criticalDuhamelGraph Q v
  let P : X →L[ℝ] X →L[ℝ] X := ((ContinuousLinearMap.compL ℝ X X X) R).comp Q
  intro hinv hbound hadm hphysical
  obtain ⟨h, hnorm, hfix⟩ := criticalResponse_fixedPoint P (R e) β hbound hadm
  change h = R e + R (Q h h) at hfix
  have hresponse : h = R (e + Q h h) := hfix.trans (map_add R _ _).symm
  have hlin : h - (Q v h + Q h v) = e + Q h h := by
    calc
      h - (Q v h + Q h v) = R (e + Q h h) -
          (Q v (R (e + Q h h)) + Q (R (e + Q h h)) v) :=
        congrArg (fun x => x - (Q v x + Q x v)) hresponse
      _ = e + Q h h := hinv _
  have hit : criticalDuhamelGraph Q (v + h) = E a := by
    rw [criticalDuhamelGraph_add, hlin]
    dsimp [e]
    abel
  exact ⟨h, hnorm, hfix, hit, hphysical _ hit⟩

end

end AttackOnStokes.Bridges.B12
