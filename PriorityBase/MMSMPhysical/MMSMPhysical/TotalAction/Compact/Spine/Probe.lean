import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! BX44, (107). The measure can be restricted to the support of a
test. No time integral with values in the Sobolev core occurs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A compact scalar probe on spatial fields. Its interval of use is
separate from its sampling map. The map can include the test weight. -/
structure Probe (V : Type) [AddCommGroup V] [Module ℝ V] where
  X : Type
  [meas : MeasurableSpace X]
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  sample : V →ₗ[ℝ] (X → ℝ)

attribute [instance] Probe.meas Probe.top Probe.compact Probe.finite

namespace Probe

variable (p : Probe V)

def read (v : V) : ℝ := ∫ a, p.sample v a ∂p.μ

def Reads (v : V) (x : ℝ) : Prop := Integrable (p.sample v) p.μ ∧ p.read v = x

theorem rhs {l b g : V} {x y : ℝ} (ν : ℝ)
    (hl : p.Reads l x) (hb : p.Reads b y) (hg : p.Reads g 0) :
    p.read (ν • l - b - g) = ν * x - y := by
  have ha := hl.1.const_mul ν
  have he : p.sample (ν • l - b - g) =
      fun a => ν * p.sample l a - p.sample b a - p.sample g a := by
    funext a
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold read
  rw [he, integral_sub (ha.sub' hb.1) hg.1, integral_sub ha hb.1, integral_const_mul]
  change ν * p.read l - p.read b - p.read g = ν * x - y
  rw [hl.2, hb.2, hg.2, sub_zero]

/-- Pointwise classical jets on a compact support. The derivative
identity is needed only in the open interval. -/
structure Regular (v dv : ℝ → V) (T : ℝ) : Prop where
  valCont : ContinuousOn (fun z : ℝ × p.X => p.sample (v z.1) z.2)
    (Icc 0 T ×ˢ univ)
  jetCont : ContinuousOn (fun z : ℝ × p.X => p.sample (dv z.1) z.2)
    (Icc 0 T ×ˢ univ)
  valInt : ∀ t ∈ Icc (0 : ℝ) T, Integrable (p.sample (v t)) p.μ
  jetMeas : ∀ t ∈ Ioo (0 : ℝ) T, AEStronglyMeasurable (p.sample (dv t)) p.μ
  deriv : ∀ a : p.X, ∀ t ∈ Ioo (0 : ℝ) T,
    HasDerivAt (fun s => p.sample (v s) a) (p.sample (dv t) a) t

private theorem uniform {v : ℝ → V} {T : ℝ}
    (h : ContinuousOn (fun z : ℝ × p.X => p.sample (v z.1) z.2)
      (Icc 0 T ×ˢ univ)) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ a : p.X, ‖p.sample (v t) a‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image h.norm
  exact ⟨C, fun t ht a => hC ⟨(t,a), ⟨ht,mem_univ _⟩, rfl⟩⟩

variable {p} {v dv : ℝ → V} {T t : ℝ}

theorem Regular.continuous (h : p.Regular v dv T) :
    ContinuousOn (fun s => p.read (v s)) (Icc 0 T) := by
  obtain ⟨C,hC⟩ := p.uniform h.valCont
  intro t ht
  change Tendsto (fun s => ∫ a, p.sample (v s) a ∂p.μ) (𝓝[Icc 0 T] t)
    (𝓝 (∫ a, p.sample (v t) a ∂p.μ))
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun s => p.sample (v s)) (f := p.sample (v t)) (μ := p.μ)
    (l := 𝓝[Icc 0 T] t) (fun _ => C)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.valInt s hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Eventually.of_forall (hC s hs)
  · exact integrable_const C
  · refine Eventually.of_forall fun a => ?_
    have he : ContinuousOn (fun s : ℝ => (s,a)) (Icc 0 T) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact (h.valCont.comp he (fun _ hs => ⟨hs,mem_univ _⟩)) t ht

theorem Regular.differentiate (h : p.Regular v dv T) (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s => p.read (v s)) (p.read (dv t)) t := by
  obtain ⟨C,hC⟩ := p.uniform h.jetCont
  have nh : Ioo (0 : ℝ) T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (p.sample (v s)) p.μ := by
    filter_upwards [nh] with s hs
    exact (h.valInt s (Ioo_subset_Icc_self hs)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => p.sample (v s)) (F' := fun s => p.sample (dv s))
    (bound := fun _ => C) nh hm (h.valInt t (Ioo_subset_Icc_self ht))
    (h.jetMeas t ht)
    (Eventually.of_forall fun a s hs => hC s (Ioo_subset_Icc_self hs) a)
    (integrable_const C) (Eventually.of_forall h.deriv)).2

end Probe
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
