import Spine.Bridges.O3TestGeometry
import Spine.Bridges.O3EuclideanVectorProduct
import Spine.Bridges.O3PeriodicVectorProduct

/-!
# O3.4: original error field and its weak gradient

A difference of two energy witnesses has the difference of their
literal weak gradients. Establish the linearity on compact spatial
tests using their genuine L² integrability. This uses the same
translation cover as the spacetime restart construction.

No uniqueness or new regularity assumption is used.
Source candidate, uncompiled.
-/
namespace AttackOnStokes.Bridges.O3ErrorGradient

open MeasureTheory Set Filter Function Topology
open scoped ENNReal Topology ContDiff InnerProductSpace
open D3_QFB.EnergyPath O3TestGeometry

noncomputable section
set_option autoImplicit false

section Geometry
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega]
    [TopologicalSpace Omega] [T2Space Omega] [OpensMeasurableSpace Omega]
    (M : Space d Omega) (C : TranslationCover M)
    [IsFiniteMeasureOnCompacts M.μ]

/-- Lift the actual spatial test through the same physical cover. -/
private theorem lift_smooth {phi : Omega → Vec d} (hphi : test M phi) :
    ContDiff ℝ ∞ (phi ∘ C.q) := by
  simpa only [Function.comp_def,C.translate_eq,zero_add] using hphi.2 (C.q 0)

private theorem test_continuous {phi : Omega → Vec d} (hphi : test M phi) :
    Continuous phi :=
  C.openQuotient.isQuotientMap.continuous_iff.mpr (lift_smooth M C hphi).continuous

private theorem dx_readout {phi : Omega → Vec d} (hphi : test M phi)
    (i : Fin d) (x : Vec d) :
    dx M phi i (C.q x) =
      fderiv ℝ (phi ∘ C.q) x (EuclideanSpace.single i 1) := by
  let e : Vec d := EuclideanSpace.single i 1
  have he : HasDerivAt (fun r : ℝ => x+r • e) e 0 := by
    simpa only [zero_add] using (hasDerivAt_const (0:ℝ) x).add
      ((hasDerivAt_id (0:ℝ)).smul_const e)
  have hf := ((lift_smooth M C hphi).differentiable (by simp) x).hasFDerivAt
  have hd := hf.comp_hasDerivAt_of_eq he (by simp)
  simpa only [dx,C.translate_eq,Function.comp_def,e] using hd.deriv

private theorem dx_continuous {phi : Omega → Vec d} (hphi : test M phi)
    (i : Fin d) : Continuous (dx M phi i) := by
  apply C.openQuotient.isQuotientMap.continuous_iff.mpr
  have hc : Continuous (fun x : Vec d =>
      fderiv ℝ (phi ∘ C.q) x (EuclideanSpace.single i 1)) :=
    ((lift_smooth M C hphi).continuous_fderiv (by simp)).clm_apply continuous_const
  convert hc using 1
  funext x
  exact dx_readout M C hphi i x

private theorem dx_compact {phi : Omega → Vec d} (hphi : test M phi)
    (i : Fin d) : HasCompactSupport (dx M phi i) := by
  apply HasCompactSupport.of_support_subset_isCompact hphi.1
  intro x hx
  by_contra hn
  obtain ⟨y,rfl⟩ := C.openQuotient.surjective x
  have hz : phi =ᶠ[𝓝 (C.q y)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have hc : Continuous (fun r : ℝ =>
      C.q (y+r • EuclideanSpace.single i 1)) :=
    C.openQuotient.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hm : Tendsto (fun r : ℝ => C.q (y+r • EuclideanSpace.single i 1))
      (𝓝 0) (𝓝 (C.q y)) := by
    simpa only [zero_smul,add_zero] using hc.continuousAt (x:=(0:ℝ))
  have hh : (fun r : ℝ => phi (M.translate (C.q y)
      (r • EuclideanSpace.single i 1))) =ᶠ[𝓝 0] 0 := by
    simpa only [C.translate_eq] using hz.comp_tendsto hm
  have he : dx M phi i (C.q y)=0 := by
    unfold dx
    rw [hh.deriv_eq]
    simp
  exact hx he

theorem test_memLp {phi : Omega → Vec d} (hphi : test M phi) :
    MemLp phi 2 M.μ ∧ ∀ i, MemLp (dx M phi i) 2 M.μ :=
  ⟨(test_continuous M C hphi).memLp_of_hasCompactSupport hphi.1,
    fun i => (dx_continuous M C hphi i).memLp_of_hasCompactSupport
      (dx_compact M C hphi i)⟩

private theorem inner_integrable {u v : Omega → Vec d}
    (hu : MemLp u 2 M.μ) (hv : MemLp v 2 M.μ) :
    Integrable (fun x => ⟪u x,v x⟫_ℝ) M.μ :=
  (hu.norm.integrable_mul hv.norm).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

/-- Subtraction of the actual weak gradient, using the original tests.
All four spatial pairings are integrable before taking differences. -/
theorem weakGradient_sub (u v : Omega → Vec d) (g h : Fin d → Omega → Vec d)
    (hu : MemLp u 2 M.μ) (hv : MemLp v 2 M.μ)
    (hg : ∀ i, MemLp (g i) 2 M.μ) (hh : ∀ i, MemLp (h i) 2 M.μ)
    (U : weakGradient M u g) (V : weakGradient M v h) :
    weakGradient M (fun x => u x-v x) (fun i x => g i x-h i x) := by
  intro i phi hphi
  obtain ⟨hp,hd⟩ := test_memLp M C hphi
  simp only [inner_sub_left]
  rw [integral_sub (inner_integrable M (hg i) hp) (inner_integrable M (hh i) hp),
    integral_sub (inner_integrable M hu (hd i)) (inner_integrable M hv (hd i))]
  have e1 := U i phi hphi
  have e2 := V i phi hphi
  linarith only [e1,e2]

variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}

/-- The error L² field and error gradient are exactly those of the
two original witnesses, at almost every nonnegative time. -/
theorem original_error_gradient (h : Witness M nu a U) (v : Witness M nu a V) :
    ∀ᵐ r ∂volume.restrict (Ici 0),
      ((fun x => (U r-V r) x) =ᵐ[M.μ] fun x => h.raw r x-v.raw r x) ∧
      (∀ i, MemLp (fun x => h.grad r i x-v.grad r i x) 2 M.μ) ∧
      weakGradient M (fun x => h.raw r x-v.raw r x)
        (fun i x => h.grad r i x-v.grad r i x) := by
  filter_upwards [h.gradient,v.gradient,
    ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with r hg hv hr
  have hu : MemLp (h.raw r) 2 M.μ := (Lp.memLp (U r)).ae_eq (h.represents r hr)
  have hb : MemLp (v.raw r) 2 M.μ := (Lp.memLp (V r)).ae_eq (v.represents r hr)
  refine ⟨?_,fun i => (hg.1 i).sub (hv.1 i),
    weakGradient_sub M C _ _ _ _ hu hb hg.1 hv.1 hg.2 hv.2⟩
  filter_upwards [Lp.coeFn_sub (U r) (V r),h.represents r hr,v.represents r hr]
    with x hsub hx hy
  rw [hsub,hx,hy]

end Geometry
#check @weakGradient_sub
#check @original_error_gradient
end
end AttackOnStokes.Bridges.O3ErrorGradient
