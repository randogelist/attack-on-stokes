import MMSMPhysical.LocalNative.Deterministic.Spine.Orders
import MMSMPhysical.LocalNative.Deterministic.Spine.Torus

/-! Synthesis from an arbitrary smooth curve. The differentiation tests
are pointwise. Uniform moment bounds come from compactness of the curve. -/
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

def Output (S : Model i M) (P : ProductFacts M) (ν : MMSM.RealViscosity) : Prop :=
  ∀ s T : ℝ, 0 ≤ s → s < T → ∀ z : ℝ → M.X,
    SmoothSlab M s T z → ModeSlab P ν s T z →
    Piece i ν s T (fun t => S.velocity (z t)) (fun t => S.pressure (S.velocity (z t)))

theorem tail_mem {s T t : ℝ} (ht : t ∈ tailSet s T) : t ∈ Icc s T := by
  refine ⟨?_,ht.2.2.le⟩
  rcases ht.2.1 with h|h
  · rw [h]; exact ht.1
  · exact h.le

def StrongAt (P : ProductFacts M) (ν : MMSM.RealViscosity) (z : ℝ → M.X) (t : ℝ) :=
  HasDerivWithinAt (fun r => twice M (z r)) (timeRHS P ν (z t)) (Ici 0) t

structure TorusTests (P : ProductFacts (lattice d)) (ν : MMSM.RealViscosity) : Prop where
  velocity : ∀ s T z, SmoothSlab (lattice d) s T z →
    ContDiffOn ℝ ∞ (fun w : ℝ × Periodic.Space d =>
      torusVelocity (z w.1) (Periodic.quotientPoint w.2)) {w | w.1 ∈ tailSet s T}
  pressure : ∀ s T z, SmoothSlab (lattice d) s T z →
    ContDiffOn ℝ ∞ (fun w : ℝ × Periodic.Space d =>
      torusPressure (torusVelocity (z w.1)) (Periodic.quotientPoint w.2)) {w | w.1 ∈ tailSet s T}
  zero : ∀ x ∈ (lattice d).smoothCore, (∫ a, torusPressure (torusVelocity x) a) = 0
  equation : ∀ s T z, SmoothSlab (lattice d) s T z → ∀ t ∈ tailSet s T, StrongAt P ν z t →
    Periodic.EquationAt ν.val (fun r => torusVelocity (z r))
      (fun r => torusPressure (torusVelocity (z r))) t

theorem torusOutput (hd : 2 ≤ d) {P : ProductFacts (lattice d)}
    (h : TorusTests P ν) : Output (torusModel d hd) P ν := by
  intro s T hs ht z hz eq
  have ha (t : ℝ) (h : t ∈ tailSet s T) :=
    (torusTransform d (z t) (hz.1 t (tail_mem h))).1
  exact ⟨h.velocity _ _ _ hz,h.pressure _ _ _ hz,
    fun t h₁ => h.equation _ _ _ hz _ h₁ (eq t h₁),fun t h₁ => (ha t h₁).2.1,
    fun t h₁ => (ha t h₁).2.2,fun t h₁ => h.zero _ (hz.1 t (tail_mem h₁))⟩

def kineticMass (v : Euclidean.Field d) :=
  ∫⁻ x : Euclidean.Space d, ENNReal.ofReal (‖v x‖ ^ 2)

def Controlled (M : Chart d Ω) (q : M.X → ℝ≥0∞) : Prop :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ M.smoothCore,
    q z ≤ ENNReal.ofReal (C * ‖M.higher k z‖ ^ 2)

theorem compact_bound {q : M.X → ℝ≥0∞} (h : Controlled M q)
    {s T : ℝ} {z : ℝ → M.X} (hz : SmoothSlab M s T z) :
    ∃ B : ℝ≥0, ∀ t ∈ tailSet s T, q (z t) ≤ (B : ℝ≥0∞) := by
  obtain ⟨k,C,hC,h⟩ := h
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hz.2 k).continuousOn
  refine ⟨Real.toNNReal (C * K^2),?_⟩
  intro t ht
  exact (h _ (hz.1 _ (tail_mem ht))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hK _ (tail_mem ht)) 2) hC))

def wholeQ (z : (angular d).X) : Euclidean.Space d → ℝ :=
  recoveredPressure (d := d) (fun _ => wholeVelocity z) 0

end MMSMPhysical.LocalNative.Deterministic
end
