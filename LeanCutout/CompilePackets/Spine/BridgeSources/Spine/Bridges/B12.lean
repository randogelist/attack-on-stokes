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

end

end AttackOnStokes.Bridges.B12
