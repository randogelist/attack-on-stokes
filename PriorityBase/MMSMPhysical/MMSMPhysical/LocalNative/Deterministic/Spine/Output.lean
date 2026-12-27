import MMSMPhysical.LocalNative.Deterministic.Spine.Moments

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic
open CXCore CXCore.HeatKernel
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] [AddCommGroup Ω]
variable {i : MMSM.Case} {ν : MMSM.RealViscosity} {M : Chart d Ω}
open scoped NNReal

structure WholeTests (P : ProductFacts (angular d)) (ν : MMSM.RealViscosity) : Prop where
  velocity : ∀ s T z, SmoothSlab (angular d) s T z →
    ContDiffOn ℝ ∞ (fun w : ℝ × Euclidean.Space d =>
      wholeVelocity (z w.1) w.2) {w | w.1 ∈ tailSet s T}
  pressure : ∀ s T z, SmoothSlab (angular d) s T z →
    ContDiffOn ℝ ∞ (fun w : ℝ × Euclidean.Space d =>
      wholeQ (z w.1) w.2) {w | w.1 ∈ tailSet s T}
  equation : ∀ s T z, SmoothSlab (angular d) s T z → ∀ t ∈ tailSet s T, StrongAt P ν z t →
    ∀ x : Euclidean.Space d,
      derivWithin (fun r : ℝ => wholeVelocity (z r) x) (Ici 0) t +
        fderiv ℝ (wholeVelocity (z t)) x (wholeVelocity (z t) x) +
        Euclidean.gradient (wholeQ (z t)) x = ν.val • Euclidean.laplacian (wholeVelocity (z t)) x
  div : ∀ w ∈ (angular d).smoothCore, ∀ x, Euclidean.divergence (wholeVelocity w) x = 0

theorem wholeOutput (hd : 2 ≤ d) {P : ProductFacts (angular d)}
    (c : WholeTransform d) (h : WholeTests P ν) : Output (wholeModel d hd) P ν := by
  intro s T hs ht z hz eq
  refine ⟨h.velocity _ _ _ hz,h.pressure _ _ _ hz,
    fun t h₁ => h.equation _ _ _ hz _ h₁ (eq t h₁),fun t h₁ => h.div _ (hz.1 _ (tail_mem h₁)),
    fun t h₁ => (c _ (hz.1 t (tail_mem h₁))).choose,?_,compact_bound (whole_kinetic hd c) hz⟩
  intro m
  obtain ⟨K,hK⟩ := compact_bound (whole_moment hd c m) hz
  exact ⟨K,ENNReal.coe_lt_top,hK⟩

end MMSMPhysical.LocalNative.Deterministic
end
