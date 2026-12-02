import Spine.Bridges.Prelude
import GGH
import Spine.M02.CriticalFixedPoint

/-! # B02 · Linearized response

Implementation brief: Spine/bridges/B02.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B02

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The derivative, inverse laws, strict correction and Gram identity at one reference. -/
def conclusion {A Z : Type*} [Zero A] [AddCommGroup Z] [Module ℝ Z]
    (ν : ℝ) (v : X) (trace : X → A) (dt stokes : X → Z)
    (B : X → X → Z) (join : A → Z → Y) : Prop :=
  let N := nativeGraph ν trace dt stokes B join
  let L := fderiv ℝ N v
  HasFDerivAt N L v ∧
    (∀ h, L h = join (trace h) (dt h + ν • stokes h + B v h + B h v)) ∧
    ∃ R : Y →L[ℝ] X,
      (∀ h, R (L h) = h) ∧ (∀ b, L (R b) = b) ∧
      (∀ e, ⟪e, R.adjoint (R e)⟫_ℝ = ‖R e‖ ^ 2) ∧
      ∃ C : X →L[ℝ] X →L[ℝ] X, (∀ h k, C h k = -R (join 0 (B h k))) ∧
        ∀ y,
          let e := y - N v
          4 * ‖C‖ * ‖R e‖ < 1 →
            ∃ w, ‖w‖ ≤ 2 * ‖R e‖ ∧ w = R e + C w w ∧ N (v + w) = y

/-- The measured Gram form follows from the adjoint law for this actual response. -/
theorem gramValue (R : Y →L[ℝ] X) (e : Y) :
    ⟪e, R.adjoint (R e)⟫_ℝ = ‖R e‖ ^ 2 := by
  rw [R.adjoint_inner_right, real_inner_self_eq_norm_sq]

end

end AttackOnStokes.Bridges.B02
