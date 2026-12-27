import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Derivative
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularForce
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Quadratic
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

theorem whole_velocity_slab (hd : 2 ≤ d) {s T : ℝ} {z : ℝ → (angular d).X}
    (hz : SmoothSlab (angular d) s T z) :
    ContDiffOn ℝ ∞ (fun w : ℝ × Euclidean.Space d =>
      wholeVelocity (z w.1) w.2) {w | w.1 ∈ tailSet s T} := by
  apply ((angularEval d).contDiff.comp_contDiffOn
    (Orbit.smooth_lifted (WP d hd) (d+2) hz)).congr
  exact fun w hw => (angularEval_spec hd (hz.1 _ (tail_mem hw)) w.2).symm

theorem wholeTests (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    WholeTests (WP d hd) ν where
  velocity := fun _ _ _ hz => whole_velocity_slab hd hz
  pressure := fun _ _ _ hz => pressure_slab hd (angularQuadratic hd) hz
  div := fun _ hx => Solenoidal.div hd hx
  equation := by
    intro s T z hz t ht hs x
    have hc := hz.1 t (tail_mem ht)
    obtain ⟨w,hw,he⟩ := Competitors.static_rate hd ν hc
    let L := (angularEval d).comp (Translation.op (WP d hd) (Orbit.coords d x))
    have ev := eval_derivative hz ht hs hw he (d+2) L
      (fun a => wholeVelocity a x) (fun _ ha => angularEval_spec hd ha x)
    change derivWithin (fun r => wholeVelocity (z r) x) (Ici 0) t = wholeVelocity w x at ev
    rw [ev, native_angularForce hd ν _ hc w hw he]
    change ν.val • Euclidean.laplacian (wholeVelocity (z t)) x -
      advect (wholeVelocity (z t)) x - Euclidean.gradient (wholeQ (z t)) x +
      advect (wholeVelocity (z t)) x + Euclidean.gradient (wholeQ (z t)) x = _
    abel

end MMSMPhysical.LocalNative.Deterministic.PW
end
