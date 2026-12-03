import Spine.Bridges.CriticalTracePressure
import Spine.Bridges.CriticalCanonicalTimeSmooth
import Spine.Bridges.CriticalJointSynthesis
import PriorityIdentities.FouriermanRatePolynomial

namespace AttackOnStokes.Bridges.CriticalPressurePolynomial
open MeasureTheory Set Filter FourierTrace StokesSpectrum CriticalMetric CriticalLifetime CriticalVelocityIntegrability
open Mejor.Fourierman
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 900000

variable {d : ℕ} {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (k : G → Velocity d) (hk : Measurable k)
  (w : G → ℝ) (hw : Measurable w) (hp : ∀ x, 0 < w x) (hsub : ∀ x y, w x ≤ w y * w (x-y))

local notation "E" => Lp (Velocity d) 1 μ
local notation "P" => Lp ℂ 1 μ

/-- Curried unprojected pressure integrand in weighted Fourier coordinates. -/
private def kernel (z y : G) : Velocity d →L[ℝ] Velocity d →L[ℝ] ℂ :=
  (-(((w z / (w y * w (z-y))) : ℝ) : ℂ) / ((‖k z‖^2 : ℝ):ℂ)) •
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp ((innerSL ℂ (k z)).restrictScalars ℝ) ((innerSL ℂ (k z)).restrictScalars ℝ)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem kernel_apply (z y : G) (a b : Velocity d) :
    kernel k w z y a b = (-((w z / (w y * w (z-y)) : ℝ):ℂ) / ((‖k z‖^2 : ℝ):ℂ)) * (⟪k z,a⟫_ℂ * ⟪k z,b⟫_ℂ) := rfl

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
include hp hsub in
private theorem kernel_bound (z y : G) (a b : Velocity d) : ‖kernel k w z y a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [kernel_apply,norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (hp z).le (mul_pos (hp y) (hp (z-y))).le),
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have hratio : w z / (w y * w (z-y)) ≤ 1 := (div_le_one (mul_pos (hp y) (hp (z-y)))).mpr (hsub z y)
  by_cases h : k z = 0
  · simp [h]; positivity
  have hn := norm_pos_iff.mpr h
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hn),norm_mul]
  calc
    _ ≤ 1 * ((‖k z‖ * ‖a‖)*(‖k z‖ * ‖b‖)) := by gcongr <;> exact norm_inner_le_norm _ _
    _ = _ := by ring

private def projected (u v : E) (z : G) : ℂ := ∫ y, kernel k w z y (u y) (v (z-y)) ∂μ

omit [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
include hk hw in
private theorem measurable_integrand (u v : E) :
    StronglyMeasurable (fun z : G × G => kernel k w z.1 z.2 (u z.2) (v (z.1-z.2))) := by
  apply Measurable.stronglyMeasurable
  simp only [kernel_apply]
  fun_prop (disch := exact (Lp.stronglyMeasurable _).measurable)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
include hk hw hp hsub in
private theorem integrable_at (u v : E) :
    ∀ᵐ z ∂μ, Integrable (fun y => kernel k w z y (u y) (v (z-y))) μ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  filter_upwards [(L1.integrable_coeFn u).norm.ae_convolution_exists L (L1.integrable_coeFn v).norm] with z h
  change Integrable (fun y => ‖u y‖ * ‖v (z-y)‖) μ at h
  exact h.mono' ((measurable_integrand μ k hk w hw u v).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun y => kernel_bound k w hp hsub z y _ _)

omit [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
include hk hw hp hsub in
private theorem bound (u v : E) : Integrable (projected μ k w u v) μ ∧ ∫ z, ‖projected μ k w u v z‖ ∂μ ≤ ‖u‖*‖v‖ := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hu := (L1.integrable_coeFn u).norm
  have hv := (L1.integrable_coeFn v).norm
  have hi := hu.integrable_convolution L hv
  have he : ∀ᵐ z ∂μ, ‖projected μ k w u v z‖ ≤ convolution (fun y => ‖u y‖) (fun y => ‖v y‖) L μ z := by
    filter_upwards [hu.ae_convolution_exists L hv] with z h
    change Integrable (fun y => ‖u y‖ * ‖v (z-y)‖) μ at h
    exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun _ => norm_nonneg _) h (.of_forall fun y => kernel_bound k w hp hsub z y _ _))
  have hi' := hi.mono' (measurable_integrand μ k hk w hw u v).integral_prod_right'.aestronglyMeasurable he
  refine ⟨hi',(integral_mono_ae hi'.norm hi he).trans_eq ?_⟩
  rw [L1.norm_eq_integral_norm u,L1.norm_eq_integral_norm v]
  exact integral_convolution L hu hv


omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
private theorem shifted {A : Type*} {f g : G → A} (h : f =ᵐ[μ] g) (z : G) :
    ∀ᵐ y ∂μ, f (z-y) = g (z-y) := by
  have pres : MeasurePreserving (fun y => z-y) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
  exact pres.quasiMeasurePreserving.ae h

/-- Bounded bilinear pressure output in the weighted Fourier L¹ coordinate
space, computed with the true pressure kernel. -/
def bilinear : E →L[ℝ] E →L[ℝ] P := by
  let A (u v : E) := (bound μ k hk w hw hp hsub u v).1.toL1 _
  have read (u v : E) : ⇑(A u v) =ᵐ[μ] projected μ k w u v :=
    (bound μ k hk w hw hp hsub u v).1.coeFn_toL1
  let B : E →ₗ[ℝ] E →ₗ[ℝ] P := LinearMap.mk₂ ℝ A (by
    intro u v b
    apply Lp.ext
    filter_upwards [read (u+v) b,read u b,read v b,Lp.coeFn_add (A u b) (A v b),
      integrable_at μ k hk w hw hp hsub u b,integrable_at μ k hk w hw hp hsub v b] with z h h₁ h₂ hs i₁ i₂
    simp only [Pi.add_apply] at hs
    rw [h,hs,h₁,h₂]
    unfold projected
    rw [← integral_add i₁ i₂]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y he
    simp only [Pi.add_apply] at he
    rw [he,map_add,add_apply]) (by
    intro c u b
    apply Lp.ext
    filter_upwards [read (c • u) b,read u b,Lp.coeFn_smul c (A u b)] with z h h₁ hs
    simp only [Pi.smul_apply] at hs
    rw [h,hs,h₁]
    unfold projected
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with y he
    simp only [Pi.smul_apply] at he
    rw [he,map_smul,smul_apply]) (by
    intro b u v
    apply Lp.ext
    filter_upwards [read b (u+v),read b u,read b v,Lp.coeFn_add (A b u) (A b v),
      integrable_at μ k hk w hw hp hsub b u,integrable_at μ k hk w hw hp hsub b v] with z h h₁ h₂ hs i₁ i₂
    simp only [Pi.add_apply] at hs
    rw [h,hs,h₁,h₂]
    unfold projected
    rw [← integral_add i₁ i₂]
    apply integral_congr_ae
    filter_upwards [shifted μ (Lp.coeFn_add u v) z] with y he
    simp only [Pi.add_apply] at he
    rw [he,map_add]) (by
    intro c b u
    apply Lp.ext
    filter_upwards [read b (c • u),read b u,Lp.coeFn_smul c (A b u)] with z h h₁ hs
    simp only [Pi.smul_apply] at hs
    rw [h,hs,h₁]
    unfold projected
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [shifted μ (Lp.coeFn_smul c u) z] with y he
    simp only [Pi.smul_apply] at he
    rw [he,map_smul])
  apply B.mkContinuous₂ 1
  intro u v
  change ‖A u v‖ ≤ _
  rw [one_mul,L1.norm_eq_integral_norm]
  exact ((integral_congr_ae ((read u v).fun_comp norm)).le).trans (bound μ k hk w hw hp hsub u v).2

private theorem read_bilinear (u v : E) : ⇑(bilinear μ k hk w hw hp hsub u v) =ᵐ[μ] projected μ k w u v :=
  (bound μ k hk w hw hp hsub u v).1.coeFn_toL1


/-- Multiplication of both inputs by the Fourier weight cancels the two
denominators in the kernel, leaving exactly the weighted pressure. -/
theorem represents (u v : E) (f g : G → Velocity d)
    (hu : ⇑u =ᵐ[μ] fun y => w y • f y) (hv : ⇑v =ᵐ[μ] fun y => w y • g y) :
    ⇑(bilinear μ k hk w hw hp hsub u v) =ᵐ[μ] fun z => w z • fouriermanPressureAmplitude μ k f g z := by
  filter_upwards [read_bilinear μ k hk w hw hp hsub u v] with z eq
  rw [eq]
  unfold projected fouriermanPressureAmplitude
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [hu,shifted μ hv z] with y ey es
  rw [ey,es,kernel_apply]
  have scal (a : ℝ) (b : Velocity d) : ⟪k z,a • b⟫_ℂ = (a:ℂ) * ⟪k z,b⟫_ℂ := by
    calc
      _ = a • ⟪k z,b⟫_ℂ := (innerSL ℂ (k z)).map_smul_of_tower a b
      _ = _ := Complex.real_smul
  rw [scal,scal]
  change _ = (w z:ℝ) • (-(⟪k z,f y⟫_ℂ * ⟪k z,g (z-y)⟫_ℂ / ((‖k z‖^2:ℝ):ℂ)))
  rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul]
  have h₁ : (w y : ℂ) ≠ 0 := by exact_mod_cast (hp y).ne'
  have h₂ : (w (z-y) : ℂ) ≠ 0 := by exact_mod_cast (hp (z-y)).ne'
  by_cases hn : k z = 0
  · simp [hn]
  · have h₃ : ((‖k z‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hn)).ne'
    field_simp [h₁,h₂,h₃]

include hk hw hp hsub in
/-- Smooth weighted Fourier velocity evolution produces smooth scalar pressure
in the very same weighted L¹ space on the entire parameter window. -/
theorem curve {O : Set ℝ} (f : ℝ → G → Velocity d) (U : ℝ → E)
    (hc : ContDiffOn ℝ ∞ U O) (hr : ∀ t ∈ O, ⇑(U t) =ᵐ[μ] fun y => w y • f t y) :
    ∃ Q : ℝ → P, ContDiffOn ℝ ∞ Q O ∧
      ∀ t ∈ O, ⇑(Q t) =ᵐ[μ] fun z => w z • fouriermanPressureAmplitude μ k (f t) (f t) z := by
  let L := bilinear μ k hk w hw hp hsub
  refine ⟨fun t => L (U t) (U t), (L.contDiff.comp_contDiffOn hc).clm_apply hc,?_⟩
  intro t ht
  exact represents μ k hk w hw hp hsub (U t) (U t) _ _ (hr t ht) (hr t ht)

#print axioms curve


include hk in
/-- Every polynomially weighted pressure amplitude is a smooth scalar L¹
curve whenever the velocity has the corresponding strong Fourier evolution. -/
theorem of_velocity (freq : G → EuclideanSpace ℝ (Fin d)) (hm : Measurable freq)
    (sub : ∀ a b, freq (a-b) = freq a-freq b) (f : ℝ → G → Velocity d) {J : Set ℝ}
    (hc : ∀ j : ℕ, ∃ U : ℝ → E, ContDiffOn ℝ ∞ U J ∧ ∀ t ∈ J, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • f t ξ)
    (h₂ : ∀ t ∈ J, MemLp (f t) 2 μ) :
    ∀ j : ℕ, ∃ Q : ℝ → P, ContDiffOn ℝ ∞ Q (J) ∧ ∀ t ∈ J,
      ⇑(Q t) =ᵐ[μ] fun z => (1 + ‖freq z‖)^j • CriticalTracePressure.modes μ k (f t) z := by
  intro j
  obtain ⟨U,hu,hr⟩ := hc j
  let W := fun z => (1 + ‖freq z‖)^j
  have meas : Measurable W := (measurable_const.add hm.norm).pow_const _
  have submul (z y : G) : W z ≤ W y * W (z-y) := by
    dsimp only [W]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have he : freq z = freq y + freq (z-y) := by rw [sub]; abel
    have hh := norm_add_le (freq y) (freq (z-y))
    rw [← he] at hh
    nlinarith [mul_nonneg (norm_nonneg (freq y)) (norm_nonneg (freq (z-y)))]
  obtain ⟨Q,hQ,hpQ⟩ := curve μ k hk W meas (fun z => by dsimp [W]; positivity) submul f U hu hr
  refine ⟨Q,hQ,fun t ht => ?_⟩
  filter_upwards [hpQ t ht] with z eq
  rw [eq,CriticalPhysical.pressure_amplitude_raw μ k (h₂ t ht) z]
  rfl

include hk in
/-- Joint smoothness of the trace pressure on an arbitrary time set, including
closed initial intervals whenever weighted velocity evolution is smooth there. -/
theorem joint_on (freq : G → EuclideanSpace ℝ (Fin d)) (hfreq : Continuous freq)
    (sub : ∀ a b, freq (a-b) = freq a-freq b) (f : ℝ → G → Velocity d) (J : Set ℝ)
    (hc : ∀ j : ℕ, ∃ U : ℝ → E, ContDiffOn ℝ ∞ U J ∧ ∀ t ∈ J, ⇑(U t) =ᵐ[μ] fun ξ => (1+‖freq ξ‖)^j • f t ξ)
    (h₂ : ∀ t ∈ J, MemLp (f t) 2 μ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fouriermanSynthesis μ freq (CriticalTracePressure.modes μ k (f z.1)) z.2) (J ×ˢ univ) :=
  CriticalJointSynthesis.smooth μ freq hfreq J _ (of_velocity μ k hk freq hfreq.measurable sub f hc h₂)

namespace Euclidean
open SpatialFlux.Euclidean
variable (n : ℕ)

/-- Every scalar weighted pressure curve of the canonical whole-space solution
is infinitely differentiable at positive times. -/
theorem canonical {ν : ℝ} (hν : 0<ν) (a : H (m n))
    (small : CriticalDomainBudget.euclideanD n * ‖CriticalMetric.Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0<δ) (hlt : δ<T) :
    let f := fun t => CriticalTracePressure.Euclidean.profile n (velocity _ true (B n) hν a t)
    ∀ j : ℕ, ∃ Q : ℝ → Lp ℂ 1 (volume : Measure (FourierTrace.Euclidean (n+2))),
      ContDiffOn ℝ ∞ Q (Ioo δ T) ∧ ∀ t ∈ Ioo δ T,
      ⇑(Q t) =ᵐ[volume] fun z => (1+‖z‖)^j • CriticalTracePressure.modes volume (SpatialFlux.Euclidean.k n) (f t) z := by
  apply of_velocity volume (SpatialFlux.Euclidean.k n) _ id measurable_id (fun _ _ => rfl) _ (CriticalCanonicalTimeSmooth.euclidean n hν a small hd hlt)
  · intro t _
    exact FluxNorm.raw_mem _ (by positivity) _
  · unfold SpatialFlux.Euclidean.k FluxEnergy.wave
    fun_prop

end Euclidean

namespace Periodic
open SpatialFlux.Periodic
variable (n : ℕ)

/-- The same weighted strong regularity holds on the full integer lattice
for pressure reconstructed from the mean-zero solution. -/
theorem canonical {ν : ℝ} (hν : 0<ν) (a : H (m n false))
    (small : CriticalDomainBudget.periodicD n * ‖CriticalMetric.Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0<δ) (hlt : δ<T) :
    let f := fun t => CriticalTracePressure.Periodic.profile n (velocity _ true (B n false) hν a t)
    ∀ j : ℕ, ∃ Q : ℝ → Lp ℂ 1 (Measure.count : Measure (SpatialFlux.Periodic.G n)),
      ContDiffOn ℝ ∞ Q (Ioo δ T) ∧ ∀ t ∈ Ioo δ T,
      ⇑(Q t) =ᵐ[Measure.count] fun z => (1+‖latticeFrequency z‖)^j •
        CriticalTracePressure.modes Measure.count (SpatialFlux.Periodic.k n) (f t) z := by
  apply of_velocity Measure.count (SpatialFlux.Periodic.k n) (measurable_of_countable _) latticeFrequency (measurable_of_countable _) _
    _ (CriticalCanonicalTimeSmooth.periodic n hν a small hd hlt)
  · intro t _
    exact CriticalTracePressure.Periodic.profile_mem n _
  · intro v w
    ext i
    exact Int.cast_sub _ _

end Periodic
#print axioms Euclidean.canonical
#print axioms Periodic.canonical

end
end AttackOnStokes.Bridges.CriticalPressurePolynomial
