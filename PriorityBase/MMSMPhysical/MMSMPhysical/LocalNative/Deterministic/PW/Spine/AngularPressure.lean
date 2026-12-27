import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularEval
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Orbit

/-! P18 and W06 share a single spatial quadratic form, evaluated at the origin. -/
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

open Translation Orbit
local notation "X" => Euclidean.Space d

/-- Only one point and one fixed Sobolev order. No spacetime paths in this test. -/
def AngularQuadratic (d : ℕ) : Prop :=
  ∃ m : ℕ, ∃ Q : (angular d).X →L[ℝ] (angular d).X →L[ℝ] ℝ,
    ∀ x ∈ (angular d).smoothCore, Q ((angular d).higher m x) ((angular d).higher m x) =
      wholeQ x 0

theorem translate_jet (hd : 2 ≤ d) {x : (angular d).X}
    (hx : x ∈ (angular d).smoothCore) (a : Fin d → ℝ) (m : ℕ) :
    (op (WP d hd) a ((angular d).higher m x)).val =ᵐ[(angular d).μ]
      (angular d).higherRaw m (op (WP d hd) a x) := by
  filter_upwards [op_ae (WP d hd) a ((angular d).higher m x), higher_spec (angular d) hx m,
    op_ae (WP d hd) a x] with k ho hh he
  rw [ho, hh, Chart.higherRaw, Chart.higherRaw, he, smul_comm]

theorem translate_velocity (hd : 2 ≤ d) (x : (angular d).X) (a y : X) :
    wholeVelocity (op (WP d hd) (coords d a) x) y = wholeVelocity x (y + a) := by
  apply PiLp.ext
  intro i
  change (𝓕⁻ (Cycles.raw (op (WP d hd) (coords d a) x) i) y).re =
    (𝓕⁻ (Cycles.raw x i) (y+a)).re
  apply congrArg Complex.re
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [(Cycles.toAngular d).quasiMeasurePreserving.ae
    (op_ae (WP d hd) (coords d a) x)] with k hk
  have he : (op (WP d hd) (coords d a) x).val ((2 * Real.pi) • k) =
      χ (angular d) (fun j => a j) ((2 * Real.pi) • k) • x.val ((2 * Real.pi) • k) := hk
  simp only [Cycles.raw, coefficients, he, PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
    AngularEvaluation.phase, inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

private theorem translate_fourier (f : X → ℂ) (a k : X) :
    𝓕 (fun y => f (y+a)) k =
      Complex.exp (((2 * Real.pi * inner ℝ k a : ℝ) : ℂ) * Complex.I) * 𝓕 f k := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  let g (y : X) := Complex.exp (((2 * Real.pi * inner ℝ k a : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (((-2 * Real.pi * inner ℝ y k : ℝ) : ℂ) * Complex.I) • f y)
  change _ = ∫ y, g y
  rw [← integral_add_right_eq_self g a]
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [g, smul_eq_mul]
  rw [← mul_assoc, ← Complex.exp_add, inner_add_left, real_inner_comm a k]
  congr 2
  push_cast
  ring

theorem translate_pressure (hd : 2 ≤ d) (x : (angular d).X) (a : X) :
    wholeQ (op (WP d hd) (coords d a) x) 0 = wholeQ x a := by
  let y := op (WP d hd) (coords d a) x
  have he (k : X) : pressureModes (wholeVelocity y) k =
      Complex.exp (((2 * Real.pi * inner ℝ k a : ℝ) : ℂ) * Complex.I) *
        pressureModes (wholeVelocity x) k := by
    unfold pressureModes
    rw [mul_neg, Finset.mul_sum]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let f (z : X) := ((wholeVelocity x z i * wholeVelocity x z j : ℝ) : ℂ)
    have h : (fun z : X => ((wholeVelocity y z i * wholeVelocity y z j : ℝ) : ℂ)) =
        fun z => f (z+a) := by
      funext z
      dsimp only [y, f]
      rw [translate_velocity hd x a z]
    rw [h, translate_fourier]
    exact mul_left_comm _ _ _
  change (𝓕⁻ (pressureModes (wholeVelocity y)) 0).re =
    (𝓕⁻ (pressureModes (wholeVelocity x)) a).re
  apply congrArg Complex.re
  rw [Real.fourierInv_eq', Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with k
  simp only [he, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, smul_eq_mul, one_mul]

theorem pressure_slab (hd : 2 ≤ d) (h : AngularQuadratic d) {s T : ℝ}
    {z : ℝ → (angular d).X} (hz : SmoothSlab (angular d) s T z) :
    ContDiffOn ℝ ∞ (fun w : ℝ × X => wholeQ (z w.1) w.2) {w | w.1 ∈ tailSet s T} := by
  obtain ⟨m, Q, hQ⟩ := h
  have hc := smooth_lifted (WP d hd) m hz
  apply ((Q.contDiff.comp_contDiffOn hc).clm_apply hc).congr
  intro w hw
  have hx := hz.1 _ (tail_mem hw)
  let a := coords d w.2
  have hy : op (WP d hd) a (z w.1) ∈ (angular d).smoothCore :=
    fun n => ⟨_, translate_jet hd hx a n⟩
  have he : (angular d).higher m (op (WP d hd) a (z w.1)) = lifted (WP d hd) m z w :=
    (angular d).encode_eq _ _ (translate_jet hd hx a m)
  exact (translate_pressure hd _ w.2).symm.trans
    ((hQ _ hy).symm.trans (congrArg (fun u => Q u u) he))

end MMSMPhysical.LocalNative.Deterministic.PW
end
