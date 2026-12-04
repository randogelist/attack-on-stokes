import Spine.Bridges.O3EuclideanNativeReference
import Spine.Bridges.O3EuclideanTransportSkew
import Spine.Bridges.CriticalClassicalSolution

/-!
# O3: finite-energy pressure of the same Euclidean native reference

The pressure Poisson multiplier is order zero: the two frequency
factors in the numerator pay for the inverse square of the wave
number. A uniform pressure-amplitude bound follows from the actual
L² velocity and Haar reflection-translation. The existing native
weighted L¹ pressure theorem then supplies every polynomial L²
pressure moment.

Use the actual inverse Fourier integral and the existing L¹/L²
Plancherel readout to identify the real pressure and its derivatives.
No spatially constant normalization is subtracted on the whole
space, since that could destroy L² membership.

Source candidate only. Native compilation remains outstanding.
-/
namespace AttackOnStokes.Bridges.O3EuclideanPressureReadout

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform ContDiff Topology
open D3_QFB.EnergyPath
open Mejor.Fourierman O3SerrinHolder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ}


/-- The order-zero pressure bound is valid also at the zero wave
number, with the native division convention. -/
theorem pressure_bound (k : Vec d → FourierTrace.Velocity d)
    (f : Vec d → FourierTrace.Velocity d) (hf : MemLp f 2 volume)
    (z : Vec d) :
    ‖CriticalTracePressure.modes volume k f z‖ ≤ (N volume 2 f)^2 := by
  let K := k z
  let g (y : Vec d) := f (z-y)
  have pres : MeasurePreserving (fun y : Vec d => z-y) volume volume := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure (Vec d)) z).comp
        (Measure.measurePreserving_neg volume)
  have hg : MemLp g 2 volume := hf.comp_measurePreserving pres
  have hn : N volume 2 g=N volume 2 f := by
    unfold N
    exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable pres)
  obtain ⟨hi,hprod⟩ := integral_product volume hf hg
  rw [hn,← pow_two] at hprod
  have hd := CriticalPressure.integrable_div volume hf hf K z
  have hdiv : ‖CriticalPressure.divergence volume k f f z‖ ≤
      ‖K‖*(N volume 2 f)^2 := by
    unfold CriticalPressure.divergence
    calc
      _ ≤ ∫ y,‖(Complex.I*⟪K,f y⟫_ℂ) • g y‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y,‖K‖*(‖f y‖*‖g y‖) := by
        apply integral_mono_ae hd.norm (hi.const_mul ‖K‖)
        exact .of_forall fun y => by
          rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
          exact (mul_le_mul_of_nonneg_right (norm_inner_le_norm K (f y))
            (norm_nonneg _)).trans_eq (by ring)
      _ = ‖K‖*(∫ y,‖f y‖*‖g y‖) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
  by_cases hk : K=0
  · simp [CriticalTracePressure.modes,show k z=0 from hk,
      CriticalPressure.zero_mode,sq_nonneg]
  · have hp : 0<‖K‖ := norm_pos_iff.mpr hk
    change ‖CriticalPressure.pressure K
      (CriticalPressure.divergence volume k f f z)‖ ≤ _
    unfold CriticalPressure.pressure
    rw [norm_mul,Complex.norm_I,one_mul,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖K‖)]
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    calc
      _ ≤ ‖K‖*‖CriticalPressure.divergence volume k f f z‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖K‖*(‖K‖*(N volume 2 f)^2) :=
        mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
      _ = _ := by ring

/-- A bounded amplitude with all polynomial L¹ moments has all
polynomial L² moments. Finiteness is established before using a
physical Plancherel representative. -/
theorem weighted_mem_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : Vec d → F) (meas : AEStronglyMeasurable p volume)
    (C : ℝ) (hC : 0≤C) (bound : ∀ z,‖p z‖≤C)
    (mom : ∀ j : ℕ, Integrable (fun z => (1+‖z‖)^j*‖p z‖)) (j : ℕ) :
    MemLp (fun z => (1+‖z‖)^j • p z) 2 volume := by
  have hm : AEStronglyMeasurable (fun z : Vec d => (1+‖z‖)^j • p z) volume :=
    ((continuous_const.add continuous_norm).pow j).aestronglyMeasurable.smul meas
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((mom (j*2)).const_mul C).mono' (hm.norm.pow 2)
  exact .of_forall fun z => by
    have hw : 0≤(1+‖z‖)^j := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _),norm_smul,Real.norm_of_nonneg hw,
      mul_pow,← pow_mul]
    have h := mul_le_mul_of_nonneg_left (bound z) (norm_nonneg (p z))
    calc
      _ ≤ (1+‖z‖)^(j*2)*(‖p z‖*C) :=
        mul_le_mul_of_nonneg_left (by simpa only [pow_two] using h) (by positivity)
      _ = _ := by ring

/-- Use the native weighted pressure result and the order-zero bound
to get every pressure frequency moment in both L¹ and L². -/
theorem pressure_moments (k : Vec d → FourierTrace.Velocity d) (hk : Measurable k)
    (f : Vec d → FourierTrace.Velocity d) (hf : MemLp f 2 volume)
    (mom : ∀ j : ℕ, Integrable (fun z => (1+‖z‖)^j*‖f z‖)) :
    let p := CriticalTracePressure.modes volume k f
    Integrable p ∧
      (∀ j : ℕ, Integrable (fun z => (1+‖z‖)^j*‖p z‖)) ∧
      ∀ j : ℕ,MemLp (fun z => (1+‖z‖)^j • p z) 2 volume := by
  let p := CriticalTracePressure.modes volume k f
  have hi : Integrable f :=
    (integrable_norm_iff hf.aestronglyMeasurable).mp (by simpa using mom 0)
  let F := hi.toL1 f
  have ep : fouriermanPressureAmplitude volume k F F=p :=
    funext (CriticalPhysical.pressure_amplitude volume k hi.coeFn_toL1 hf)
  have ip := (fourierman_pressure_L1 volume k hk F F).1
  rw [ep] at ip
  have mp (j : ℕ) : Integrable (fun z => (1+‖z‖)^j*‖p z‖) :=
    CriticalPhysical.raw_pressure_weighted volume id measurable_id
      (fun _ _ => rfl) k hk f hf mom j
  exact ⟨ip,mp,weighted_mem_two p ip.aestronglyMeasurable
    ((N volume 2 f)^2) (sq_nonneg _) (pressure_bound k f hf) mp⟩

/-- The real inverse Fourier synthesis of a scalar L¹∩L²
amplitude belongs to physical L². The proof uses the actual
Plancherel compatibility, not just a bounded pointwise synthesis. -/
theorem real_synthesis_mem (p : Vec d → ℂ) (hi : Integrable p)
    (hp : MemLp p 2 volume) :
    MemLp (fun x => (fouriermanSynthesis volume id p x).re) 2 volume := by
  have h : MemLp (𝓕 p) 2 volume :=
    (Lp.memLp (𝓕 (hp.toLp p) : O3EuclideanProductReadout.Scalar d)).ae_eq
      (O3EuclideanProductReadout.fourier_L1_L2 p hi hp)
  have hn := h.comp_measurePreserving
    (Measure.measurePreserving_neg (volume : Measure (Vec d)))
  have hs : MemLp (fouriermanSynthesis volume id p) 2 volume := by
    apply hn.ae_eq
    exact .of_forall fun x => by
      change 𝓕 p (-x)=fouriermanSynthesis volume id p x
      rw [← Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq]
      rfl
  exact Complex.reCLM.comp_memLp hs

/-- First derivative of a real scalar synthesis is the real
synthesis of its exact angular multiplier. -/
theorem real_synthesis_dx (p : Vec d → ℂ)
    (mom : ∀ j : ℕ, Integrable (fun z => (1+‖z‖)^j*‖p z‖))
    (hi : Integrable p) (i : Fin d) (x : Vec d) :
    dx (euclidean d) (fun y => (fouriermanSynthesis volume id p y).re) i x =
      (fouriermanSynthesis volume id (fun z =>
        (Complex.I*fouriermanWave z.ofLp i) • p z) x).re := by
  let b := fouriermanSynthesis volume id p
  have hb : ContDiff ℝ ∞ b :=
    CriticalSpatialSynthesis.smooth volume id MeasurableEmbedding.id p mom
  have hreal : ContDiff ℝ ∞ (fun x => (b x).re) :=
    Complex.reCLM.contDiff.comp hb
  have h1 : Integrable (fun z : Vec d => ‖z‖*‖p z‖) := by
    apply (mom 1).mono' (continuous_norm.aestronglyMeasurable.mul hi.norm.aestronglyMeasurable)
    exact .of_forall fun z => by
      rw [Real.norm_of_nonneg (by positivity),pow_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  rw [O3EuclideanCurlCore.dx_eq_fderiv _ hreal]
  have H := congrArg (fun L : Vec d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
    (Complex.reCLM.hasFDerivAt.comp x
      (hb.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [H]
  change (fderiv ℝ b x (EuclideanSpace.single i 1)).re=_
  rw [show fderiv ℝ b x (EuclideanSpace.single i 1)=_ from
    fourierman_synthesis_partial volume id measurable_id hi h1 i x]

/-- Every first angular multiplier is controlled by one polynomial
weight. -/
theorem angular_bound (i : Fin d) (z : Vec d) :
    ‖Complex.I*fouriermanWave z.ofLp i‖≤(2*Real.pi)*(1+‖z‖) := by
  rw [norm_mul,Complex.norm_I,one_mul]
  change ‖(↑(2*Real.pi*z i) : ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
  have h := PiLp.norm_apply_le z i
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
    h.trans (show ‖z‖≤1+‖z‖ by linarith)) (by positivity)

/-- The literal native pressure is a permissible smooth H¹ test
for the whole-space weak divergence. The pressure gauge is fixed
to the unshifted synthesis. -/
theorem pressure_smoothH1 (k : Vec d → FourierTrace.Velocity d) (hk : Measurable k)
    (f : Vec d → FourierTrace.Velocity d) (hf : MemLp f 2 volume)
    (mom : ∀ j : ℕ, Integrable (fun z => (1+‖z‖)^j*‖f z‖)) :
    O3EuclideanWeakTests.SmoothH1 (fun x =>
      (fouriermanSynthesis volume id (CriticalTracePressure.modes volume k f) x).re) := by
  let p := CriticalTracePressure.modes volume k f
  obtain ⟨ip,mp,lp⟩ := pressure_moments k hk f hf mom
  have hp : MemLp p 2 volume := by simpa only [pow_zero,one_smul] using lp 0
  have smooth := CriticalSpatialSynthesis.smooth volume id MeasurableEmbedding.id p mp
  refine ⟨Complex.reCLM.contDiff.comp smooth,real_synthesis_mem p ip hp,?_⟩
  intro i
  let q (z : Vec d) := (Complex.I*fouriermanWave z.ofLp i) • p z
  have hqm : AEStronglyMeasurable q volume := by
    unfold q
    apply AEStronglyMeasurable.smul _ ip.aestronglyMeasurable
    exact (show Continuous (fun z : Vec d => Complex.I*fouriermanWave z.ofLp i) by
      change Continuous (fun z : Vec d => Complex.I*(↑(2*Real.pi*z i):ℂ))
      fun_prop).aestronglyMeasurable
  have bound (z : Vec d) : ‖q z‖≤(2*Real.pi)*((1+‖z‖)*‖p z‖) := by
    rw [q,norm_smul]
    exact (mul_le_mul_of_nonneg_right (angular_bound i z) (norm_nonneg _)).trans_eq (by ring)
  have iq : Integrable q := by
    apply ((mp 1).const_mul (2*Real.pi)).mono' hqm
    exact .of_forall fun z => by simpa only [pow_one] using bound z
  have lq : MemLp q 2 volume := by
    apply ((lp 1).const_smul (2*Real.pi)).mono' hqm
    exact .of_forall fun z => by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0≤2*Real.pi),
        pow_one,Real.norm_of_nonneg (by positivity : 0≤1+‖z‖)]
      exact bound z
  have E : dx (euclidean d) (fun x => (fouriermanSynthesis volume id p x).re) i =
      fun x => (fouriermanSynthesis volume id q x).re :=
    funext (real_synthesis_dx p mp ip i)
  rw [E]
  exact real_synthesis_mem q iq lq

section Canonical

variable (n : ℕ) {nu : ℝ} (hnu : 0<nu) (a : StokesSpectrum.H (CriticalEuclidean.M n))
variable (small : CriticalDomainBudget.euclideanD n*
  ‖CriticalMetric.Q (CriticalMetric.physical (CriticalEuclidean.M n) true) n a‖<nu)

local notation "d" => (n+2)
local notation "M" => CriticalEuclidean.M n

def pressure (t : ℝ) (x : Vec d) : ℝ :=
  (fouriermanSynthesis volume id (CriticalTracePressure.modes volume
    (SpatialFlux.Euclidean.k n) (O3NativeBesselTime.profile n hnu a t)) x).re

/-- The canonical reference provides the exact finite-energy pressure
required by the Euclidean signed-rate comparison. -/
theorem native_pressure_H1 {t : ℝ} (ht : 0<t) :
    O3EuclideanWeakTests.SmoothH1 (pressure n hnu a t) := by
  have hT : 0<t+1 := by linarith
  obtain ⟨z,hT',hi,sol,trace,_,_⟩ := (CriticalGlobal.euclidean n hnu a small).1 (t+1) hT
  have hmem : t∈Ioc 0 (t+1) := ⟨ht,by linarith⟩
  have mom := CriticalVelocityIntegrability.euclidean
    (CriticalEndpoint.trace M hT' z t) ((n:ℝ)/2) (by positivity)
    (CriticalInteriorPhysical.euclidean_slab n hT' hnu z sol t hmem)
  rw [trace ⟨ht.le,hmem.2⟩] at mom
  unfold pressure
  apply pressure_smoothH1 _ _
    (O3NativeBesselTime.profile n hnu a t)
    (FluxNorm.raw_mem _ (by positivity) _) mom
  unfold SpatialFlux.Euclidean.k FluxEnergy.wave
  fun_prop

end Canonical

#check @pressure_bound
#check @pressure_moments
#check @pressure_smoothH1
#check @native_pressure_H1
end
end AttackOnStokes.Bridges.O3EuclideanPressureReadout
