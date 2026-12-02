import Spine.Bridges.CriticalConvolution
import Spine.Bridges.WR05C_L5_TRACE_Native
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace AttackOnStokes.Bridges.ProjectedTensor
open MeasureTheory FourierTrace Set
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

/-- Transverse projection onto the orthogonal complement of the wave vector.
At zero wave number the projection is the identity. -/
abbrev project {d : ℕ} (k : Velocity d) := (ℂ ∙ k)ᗮ.starProjection

theorem project_formula {d : ℕ} (k a : Velocity d) :
    project k a = a - (⟪k,a⟫_ℂ / ((‖k‖^2 : ℝ) : ℂ)) • k := by
  rw [project,Submodule.starProjection_orthogonal_val,Submodule.starProjection_singleton]
  rfl

theorem transverse {d : ℕ} (k a : Velocity d) : ⟪k, project k a⟫_ℂ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp ((ℂ ∙ k)ᗮ.starProjection_apply_mem a)

/-- The Fourier divergence of the ordered tensor a⊗b at wave vector k,
followed by the physical Leray projection. The wave vector contains 2π. -/
def flux {d : ℕ} (k a b : Velocity d) : Velocity d := project k ((Complex.I * ⟪k,a⟫_ℂ) • b)

theorem flux_add_left {d : ℕ} (k a b c : Velocity d) : flux k (a+b) c = flux k a c + flux k b c := by
  simp only [flux,inner_add_right,mul_add,add_smul,map_add]
theorem flux_add_right {d : ℕ} (k a b c : Velocity d) : flux k a (b+c) = flux k a b + flux k a c := by
  simp only [flux,smul_add,map_add]
theorem flux_smul_left {d : ℕ} (r : ℝ) (k a b : Velocity d) : flux k (r • a) b = r • flux k a b := by
  rw [← Complex.coe_smul,flux,inner_smul_right,show Complex.I*((r:ℂ)*⟪k,a⟫_ℂ) = (r:ℂ)*(Complex.I*⟪k,a⟫_ℂ) by ring,mul_smul,map_smul,Complex.coe_smul]; rfl
theorem flux_smul_right {d : ℕ} (r : ℝ) (k a b : Velocity d) : flux k a (r • b) = r • flux k a b := by
  rw [← Complex.coe_smul,flux,smul_comm,map_smul,Complex.coe_smul]; rfl

theorem norm_flux {d : ℕ} (k a b : Velocity d) : ‖flux k a b‖ ≤ ‖k‖*‖a‖*‖b‖ := by
  apply ((ℂ ∙ k)ᗮ.norm_starProjection_apply_le _).trans
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm k a) (norm_nonneg _)

theorem measurable_flux {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {k a b : Ω → Velocity d}
    (hk : Measurable k) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => flux (k x) (a x) (b x)) := by
  simp_rw [flux,project_formula]
  have hi : Measurable (fun x => ⟪k x,a x⟫_ℂ) := continuous_inner.measurable.comp (hk.prodMk ha)
  have hc : Measurable (fun x => (Complex.I*⟪k x,a x⟫_ℂ) • b x) := (measurable_const.mul hi).smul hb
  exact hc.sub (((continuous_inner.measurable.comp (hk.prodMk hc)).div
    (Complex.continuous_ofReal.measurable.comp (hk.norm.pow_const 2))).smul hk)

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {d : ℕ}

def integral (k u v : Ω → Velocity d) (z : Ω) : Velocity d :=
  ∫ x, flux (k z) (u x) (v (z-x)) ∂μ

omit [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddRightInvariant] in
theorem integrable_flux {u v : Ω → Velocity d} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (k : Velocity d) (z : Ω) :
    Integrable (fun x => flux k (u x) (v (z-x))) μ := by
  have pres : MeasurePreserving (fun x => z-x) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
  have hv' := hv.comp_measurePreserving pres
  have h := hu.norm.integrable_mul hv'.norm
  refine (h.const_mul ‖k‖).mono' ?_ (.of_forall fun x => ?_)
  · have hinner : AEStronglyMeasurable (fun x => ⟪k,u x⟫_ℂ) μ :=
      (innerSL ℂ k).continuous.comp_aestronglyMeasurable hu.1
    have hvel : AEStronglyMeasurable (fun x => v (z-x)) μ := hv'.1
    exact (project k).continuous.comp_aestronglyMeasurable ((aestronglyMeasurable_const.mul hinner).smul hvel)
  · simpa only [mul_assoc,Pi.mul_apply,Function.comp_apply] using norm_flux k (u x) (v (z-x))

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem enorm_integral (k u v : Ω → Velocity d) (z : Ω) :
    ‖integral μ k u v z‖ₑ ≤ ‖k z‖ₑ * SobolevProduct.envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖v x‖ₑ) z := by
  apply (enorm_integral_le_lintegral_enorm _).trans
  rw [SobolevProduct.envelope,← lintegral_const_mul' _ _ (by simp : ‖k z‖ₑ ≠ ⊤)]
  apply lintegral_mono; intro x
  simpa only [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm,mul_assoc] using
    ENNReal.ofReal_le_ofReal (norm_flux (k z) (u x) (v (z-x)))

#print axioms norm_flux
#print axioms enorm_integral
end
end AttackOnStokes.Bridges.ProjectedTensor
