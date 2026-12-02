import Spine.Bridges.FluxEnergy
import Spine.Bridges.FourierProjection

namespace AttackOnStokes.Bridges.FluxAlgebra
open MeasureTheory Set FourierTrace FourierProjection ProjectedTensor
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
variable {d : ℕ}

theorem conjugate_inner (a b : Velocity d) :
    ⟪conjugate d a,conjugate d b⟫_ℂ = conj ⟪a,b⟫_ℂ := by
  simp [PiLp.inner_apply,RCLike.inner_apply,map_sum]

theorem flux_neg (k a b : Velocity d) (hk : conjugate d k=k) :
    flux (-k) (conjugate d a) (conjugate d b) = conjugate d (flux k a b) := by
  have he : ⟪k,conjugate d a⟫_ℂ = conj ⟪k,a⟫_ℂ := by simpa only [hk] using conjugate_inner k a
  have hscale (c : ℂ) (v : Velocity d) : conjugate d (c • v) = conj c • conjugate d v := by
    ext i; simp
  have hp (v : Velocity d) : project k (conjugate d v) = conjugate d (project k v) := by
    have hh : ⟪k,conjugate d v⟫_ℂ = conj ⟪k,v⟫_ℂ := by simpa only [hk] using conjugate_inner k v
    rw [project_formula,project_formula,hh,map_sub,hscale,hk]; simp
  have hneg (v : Velocity d) : project (-k) v = project k v := by
    rw [project_formula,project_formula]
    simp [neg_div,sub_eq_add_neg]
  rw [flux,flux,hneg,← hp,hscale,inner_neg_left,he]; simp

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

omit [SecondCountableTopology Ω] [SFinite μ] in
private theorem sub_preserving (z : Ω) : MeasurePreserving (fun x => z-x) μ μ := by
  simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)

theorem congr_ae (k : Ω → Velocity d) {u v u' v' : Ω → Velocity d} (hu : u=ᵐ[μ]u') (hv : v=ᵐ[μ]v') (z : Ω) :
    integral μ k u v z=integral μ k u' v' z := by
  apply integral_congr_ae
  filter_upwards [hu,(sub_preserving μ z).quasiMeasurePreserving.ae hv] with x hx hy
  rw [hx,show v (z-x)=v' (z-x) from hy]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem add_left (k : Ω → Velocity d) {u v w : Ω → Velocity d} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (z : Ω) :
    integral μ k (u+v) w z = integral μ k u w z + integral μ k v w z := by
  simp only [ProjectedTensor.integral,Pi.add_apply,flux_add_left,integral_add (integrable_flux μ hu hw _ z) (integrable_flux μ hv hw _ z)]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem add_right (k : Ω → Velocity d) {u v w : Ω → Velocity d} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) (z : Ω) :
    integral μ k u (v+w) z = integral μ k u v z + integral μ k u w z := by
  simp only [ProjectedTensor.integral,Pi.add_apply,flux_add_right,integral_add (integrable_flux μ hu hv _ z) (integrable_flux μ hu hw _ z)]

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem smul_left (c : ℝ) (k u v : Ω → Velocity d) (z : Ω) :
    integral μ k (c • u) v z = c • integral μ k u v z := by
  simp only [ProjectedTensor.integral,Pi.smul_apply,flux_smul_left,integral_smul]

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem smul_right (c : ℝ) (k u v : Ω → Velocity d) (z : Ω) :
    integral μ k u (c • v) z = c • integral μ k u v z := by
  simp only [ProjectedTensor.integral,Pi.smul_apply,flux_smul_right,integral_smul]

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
theorem measurable {k u v : Ω → Velocity d} (hk : Measurable k) (hu : Measurable u) (hv : Measurable v) :
    Measurable (integral μ k u v) :=
  ((measurable_flux (hk.comp measurable_fst) (hu.comp measurable_snd)
    (hv.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

theorem reality (k u v : Ω → Velocity d) (hk : ∀ z, conjugate d (k z)=k z)
    (hodd : ∀ z, k (-z)= -(k z)) (hu : ∀ᵐ x ∂μ, u (-x) = conjugate d (u x))
    (hv : ∀ᵐ x ∂μ, v (-x) = conjugate d (v x)) (z : Ω) :
    integral μ k u v (-z) = conjugate d (integral μ k u v z) := by
  rw [ProjectedTensor.integral,← integral_neg_eq_self]
  change (∫ x, flux (k (-z)) (u (-x)) (v (-z-(-x))) ∂μ) = _
  rw [show conjugate d (integral μ k u v z) = ∫ x, conjugate d (flux (k z) (u x) (v (z-x))) ∂μ from
    ((conjugate d).toContinuousLinearEquiv.integral_comp_comm _).symm]
  apply integral_congr_ae
  filter_upwards [hu,(sub_preserving μ z).quasiMeasurePreserving.ae hv] with x h1 h2
  rw [hodd,h1,show -z-(-x) = -(z-x) by abel,show v (-(z-x)) = conjugate d (v (z-x)) from h2,flux_neg _ _ _ (hk z)]

omit [SecondCountableTopology Ω] [SFinite μ] in
theorem integral_transverse {k u v : Ω → Velocity d} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (z : Ω) :
    ⟪k z,integral μ k u v z⟫_ℂ=0 := by
  change (innerSL ℂ (k z)) (∫ x, flux (k z) (u x) (v (z-x)) ∂μ) = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_flux μ hu hv _ z)]
  simp only [innerSL_apply_apply,flux,transverse,integral_zero]

#print axioms reality
#print axioms integral_transverse
end
end AttackOnStokes.Bridges.FluxAlgebra