import Spine.Bridges.SpatialTensor
import Mathlib.MeasureTheory.Group.Prod
namespace AttackOnStokes.Bridges.KineticCancellation
open MeasureTheory Set FourierTrace FourierProjection ProjectedTensor
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {n : ℕ}

private theorem re_inner (a b : Velocity n) : ⟪a,b⟫_ℝ=(⟪a,b⟫_ℂ).re := by
  simp [PiLp.inner_apply,Complex.re_sum]

private theorem proj_inner {k v w : Velocity n} (hw : ⟪k,w⟫_ℂ=0) :
    ⟪project k v,w⟫_ℂ=⟪v,w⟫_ℂ := by
  have H := ((ℂ ∙ k)ᗮ).starProjection_inner_eq_zero v w (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw)
  rw [inner_sub_left,sub_eq_zero] at H; exact H.symm

private theorem skew_scalar (c e : ℂ) : ((conj (Complex.I*conj c))*(conj e)).re = -((conj (Complex.I*c))*e).re := by
  simp [Complex.mul_re,Complex.mul_im]; ring

/-- Reversing the advecting frequency exchanges the two tested factors and
negates their real duality pairing. -/
theorem skew {k l a b c : Velocity n} (h : ⟪l,a⟫_ℂ=⟪k,a⟫_ℂ) (hr : conjugate n l=l)
    (hb : ⟪l,b⟫_ℂ=0) (hc : ⟪k,c⟫_ℂ=0) :
    ⟪flux l (conjugate n a) c,b⟫_ℝ= -⟪flux k a b,c⟫_ℝ := by
  have hh : ⟪l,conjugate n a⟫_ℂ=conj ⟪k,a⟫_ℂ := by
    simpa only [hr,h] using FluxAlgebra.conjugate_inner l a
  rw [re_inner,re_inner,flux,flux,proj_inner hb,proj_inner hc,inner_smul_left,inner_smul_left,hh,← inner_conj_symm c b]
  exact skew_scalar _ _

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]

def trilinear (k u : Ω → Velocity n) (p : Ω × Ω) := ⟪flux (k p.2) (u p.1) (u (p.2-p.1)),u p.2⟫_ℝ

omit [SecondCountableTopology Ω] in
/-- Exact ordinary kinetic-energy cancellation for a real transverse field.
The integrability of its absolute trilinear product permits Fubini, including
the counting-measure Fourier sum. -/
theorem zero {k u : Ω → Velocity n} (hk : ∀ a z, k (z-a)=k z-k a) (kr : ∀ z, conjugate n (k z)=k z)
    (hu : MemLp u 2 μ) (hr : ∀ᵐ a ∂μ, u (-a)=conjugate n (u a)) (ht : ∀ᵐ z ∂μ, ⟪k z,u z⟫_ℂ=0)
    (hi : Integrable (trilinear k u) (μ.prod μ)) :
    (∫ z, ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ ∂μ) = 0 := by
  let t (a z : Ω) := trilinear k u (a,z)
  have he (z : Ω) : ⟪ProjectedTensor.integral μ k u u z,u z⟫_ℝ = ∫ a, t a z ∂μ := by
    rw [real_inner_comm]
    have H := (innerSL ℝ (u z)).integral_comp_comm (integrable_flux μ hu hu (k z) z)
    exact H.symm.trans (integral_congr_ae (.of_forall fun a => real_inner_comm (flux (k z) (u a) (u (z-a))) (u z)))
  have hs : ∀ᵐ a ∂μ, (∫ z, t (-a) z ∂μ) = -(∫ z, t a z ∂μ) := by
    filter_upwards [hr,ht] with a ha hA
    rw [← integral_sub_right_eq_self (t (-a)) a,← integral_neg]
    apply integral_congr_ae
    have H := (measurePreserving_sub_right μ a).quasiMeasurePreserving.ae ht
    filter_upwards [ht,H] with z hZ hW
    change ⟪flux (k (z-a)) (u (-a)) (u (z-a-(-a))),u (z-a)⟫_ℝ= - ⟪flux (k z) (u a) (u (z-a)),u z⟫_ℝ
    rw [ha,show z-a-(-a)=z by abel]
    exact skew (by rw [hk,inner_sub_left,hA,sub_zero]) (kr _) hW hZ
  let I := ∫ a, ∫ z, t a z ∂μ ∂μ
  have negI : I= -I := by
    change (∫ a, ∫ z, t a z ∂μ ∂μ) = -(∫ a, ∫ z, t a z ∂μ ∂μ)
    calc (∫ a, ∫ z, t a z ∂μ ∂μ) = ∫ a, ∫ z, t (-a) z ∂μ ∂μ := (integral_neg_eq_self (fun a => ∫ z,t a z ∂μ) μ).symm
         _ = ∫ a, -(∫ z, t a z ∂μ) ∂μ := integral_congr_ae hs
         _ = _ := integral_neg _
  have zeroI : I=0 := by linarith
  simp_rw [he]
  have swap := integral_integral_swap (μ:=μ) (ν:=μ) (f:=t) hi
  exact swap.symm.trans zeroI

omit [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] in
/-- The nonnegative Sobolev tensor majorant supplies the absolute integral
needed for the antisymmetry argument. -/
theorem integrable_trilinear {k u : Ω → Velocity n} (hk : Measurable k) (hu : Measurable u)
    (env : (∫⁻ z, (SobolevProduct.envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ) z)^2 ∂μ) ≠ ⊤)
    (high : (∫⁻ z, (‖k z‖ₑ*‖u z‖ₑ)^2 ∂μ) ≠ ⊤) : Integrable (trilinear k u) (μ.prod μ) := by
  let f (z : Ω) := SobolevProduct.envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ) z
  let g (z : Ω) := ‖k z‖ₑ*‖u z‖ₑ
  have nmeas : Measurable (fun p : Ω×Ω => ‖u p.2‖ₑ*‖u (p.1-p.2)‖ₑ) := (hu.enorm.comp measurable_snd).mul (hu.enorm.comp (measurable_fst.sub measurable_snd))
  have hf : Measurable f := nmeas.lintegral_prod_right'
  have hg : Measurable g := hk.enorm.mul hu.enorm
  have mt : Measurable (trilinear k u) := continuous_inner.measurable.comp <|
    (measurable_flux (hk.comp measurable_snd) (hu.comp measurable_fst) (hu.comp (measurable_snd.sub measurable_fst))).prodMk (hu.comp measurable_snd)
  refine ⟨mt.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have H := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.aemeasurable hg.aemeasurable) 2
  have sq : (∫⁻ z, f z*g z ∂μ)^2 ≤ (∫⁻ z, (f z)^2 ∂μ)*(∫⁻ z, (g z)^2 ∂μ) := by
    simpa only [Pi.mul_apply,ENNReal.rpow_two,one_div,mul_pow,← Nat.cast_ofNat (R:=ℝ) (n:=2),ENNReal.rpow_inv_natCast_pow (by decide : (2:ℕ)≠0),ENNReal.rpow_natCast] using H
  have fin : (∫⁻ z, f z*g z ∂μ) < ⊤ := by
    by_contra! h; rw [top_unique h] at sq
    exact (ENNReal.mul_ne_top env high) (top_unique (by simpa using sq))
  apply lt_of_le_of_lt _ fin
  rw [lintegral_prod _ mt.enorm.aemeasurable,lintegral_lintegral_swap (f:=fun a z => ‖trilinear k u (a,z)‖ₑ) mt.enorm.aemeasurable]
  apply lintegral_mono; intro z
  change (∫⁻ a, ‖trilinear k u (a,z)‖ₑ ∂μ) ≤ SobolevProduct.envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖u x‖ₑ) z*g z
  rw [SobolevProduct.envelope,← lintegral_mul_const' (g z) _ (by dsimp [g]; finiteness)]
  apply lintegral_mono; intro a
  change ‖⟪flux (k z) (u a) (u (z-a)),u z⟫_ℝ‖ₑ ≤ ‖u a‖ₑ*‖u (z-a)‖ₑ*(‖k z‖ₑ*‖u z‖ₑ)
  have HI := norm_inner_le_norm (𝕜:=ℝ) (flux (k z) (u a) (u (z-a))) (u z)
  have HH := (HI.trans (mul_le_mul_of_nonneg_right (norm_flux (k z) (u a) (u (z-a))) (norm_nonneg _))).trans_eq
    (by ring : ‖k z‖*‖u a‖*‖u (z-a)‖*‖u z‖=‖u a‖*‖u (z-a)‖*(‖k z‖*‖u z‖))
  simpa only [ENNReal.ofReal_mul (norm_nonneg _),ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ofReal_norm] using ENNReal.ofReal_le_ofReal HH

#print axioms integrable_trilinear
#print axioms zero
end
end AttackOnStokes.Bridges.KineticCancellation