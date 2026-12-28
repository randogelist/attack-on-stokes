import MMSMPhysical.TotalAction.Compact.Spine.Integrable

/-! BX44. The carrier is generally incomplete. Ask only for representation
of each scalar functional inside the carrier. Linearity of the resulting
operator follows from the actual integrals and separation by the core. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies
set_option backward.isDefEq.respectTransparency false

private def linearOfPair {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V → W)
    (h : ∀ (x y : V) (r : ℝ), F (x + r • y) = F x + r • F y) : V →ₗ[ℝ] W where
  toFun := F
  map_add' x y := by simpa only [one_smul] using h x y 1
  map_smul' r y := by
    have hz : F 0 = 0 := by
      have he : F 0 + F 0 = F 0 + 0 := by
        simpa only [one_smul,add_zero] using (h 0 0 1).symm
      exact add_left_cancel he
    change F (r • y) = r • F y
    simpa only [hz,zero_add] using h 0 y r

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] {d : ℕ} (a : Frequencies X d)

def Represented : Prop := ∀ f g : ↥(a.core), ∃ u : ↥(a.core), ∀ h : ↥(a.core),
  ⟪h,u⟫ = ∫ z, a.triad f g h z ∂a.σ.prod a.σ

private theorem lin_ae (f g : ↥(a.core)) (r : ℝ) :
    ∀ᵐ x ∂a.σ, (f + r • g : ↥(a.core)).val x = f.val x + r • g.val x := by
  filter_upwards [Lp.coeFn_add f.val (r • g.val),Lp.coeFn_smul r g.val] with x hx hy
  change (f.val + r • g.val : Lp (Components d) 2 a.σ) x = _
  simpa only [Pi.add_apply,hy,Pi.smul_apply] using hx

variable {a} [MeasurableAdd₂ X] [SFinite a.σ]

private theorem pair_integral {μ : Measure (X × X)} {F G K : X × X → ℝ}
    (r : ℝ) (hf : Integrable F μ) (hg : Integrable G μ)
    (h : ∀ᵐ z ∂μ, K z = F z + r * G z) :
    (∫ z, K z ∂μ) = (∫ z, F z ∂μ) + r * ∫ z, G z ∂μ := by
  rw [← integral_const_mul,← integral_add hf (hg.const_mul r)]
  exact integral_congr_ae h

theorem Grid.realize (p : a.Grid) (ha : Measurable a.wave) (rep : a.Represented) :
    ∃ B, a.TransportLaw B := by
  let u := fun f g => (rep f g).choose
  have hu (f g h : ↥(a.core)) :
      ⟪h,u f g⟫ = ∫ z, a.triad f g h z ∂a.σ.prod a.σ := (rep f g).choose_spec h
  have hr (f g g' : ↥(a.core)) (r : ℝ) : u f (g + r • g') = u f g + r • u f g' := by
    apply ext_inner_left ℝ
    intro h
    rw [inner_add_right,real_inner_smul_right,hu f (g + r • g') h,hu f g h,hu f g' h]
    refine pair_integral r (p.triad_integrable ha f g h) (p.triad_integrable ha f g' h) ?_
    have he : ∀ᵐ z ∂a.σ.prod a.σ,
        (g + r • g' : ↥(a.core)).val z.2 = g.val z.2 + r • g'.val z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := a.σ) (ν := a.σ)).ae (a.lin_ae g g' r)
    filter_upwards [he] with z hz
    unfold triad
    rw [hz,inner_add_right,inner_smul_right_eq_smul,mul_add,mul_smul_comm,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  have hl (f f' g : ↥(a.core)) (r : ℝ) : u (f + r • f') g = u f g + r • u f' g := by
    apply ext_inner_left ℝ
    intro h
    rw [inner_add_right,real_inner_smul_right,hu (f + r • f') g h,hu f g h,hu f' g h]
    refine pair_integral r (p.triad_integrable ha f g h) (p.triad_integrable ha f' g h) ?_
    have he : ∀ᵐ z ∂a.σ.prod a.σ,
        (f + r • f' : ↥(a.core)).val z.1 = f.val z.1 + r • f'.val z.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := a.σ) (ν := a.σ)).ae (a.lin_ae f f' r)
    filter_upwards [he] with z hz
    unfold triad
    rw [hz,inner_add_right,inner_smul_right_eq_smul,mul_add,mul_smul_comm,
      add_mul,smul_mul_assoc,Complex.add_re,Complex.smul_re,smul_eq_mul]
  let L := fun f => linearOfPair (u f) (hr f)
  have he (f f' : ↥(a.core)) (r : ℝ) : L (f + r • f') = L f + r • L f' := by
    apply LinearMap.ext
    intro g
    exact hl f f' g r
  exact ⟨linearOfPair L he,hu⟩

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
