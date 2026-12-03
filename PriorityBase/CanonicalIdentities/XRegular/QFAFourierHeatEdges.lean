import XRegular.QFAMovingTestEdges
import XRegular.QFAMildDissipation
import PriorityIdentities.FouriermanRestart
import Mathlib.MeasureTheory.Integral.Prod

/-! S01: Fourier L¹ admission of the actual native H¹ mild window.
The free term uses the existing homogeneous first-moment radial heat
bound. Split the forcing heat lag in half to gain the missing first
moment from unweighted L². The critical time convolution has powers
-3/4 and -1/4; its integral is independent of the window duration.
These are proof candidates, not compiler receipts. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open Mejor.Fourierman H1Spectral
open scoped FourierTransform ENNReal Interval Topology

noncomputable section

abbrev FourierL1 := Lp ComplexVector 1 (volume : Measure Space)

def qfaWave (ξ : Space) : ComplexVector := fouriermanWave ξ.ofLp

theorem qfaWave_measurable : Measurable qfaWave := by
  unfold qfaWave fouriermanWave
  fun_prop

theorem qfaWave_norm (ξ : Space) : ‖qfaWave ξ‖ = 2 * Real.pi * ‖ξ‖ := by
  rw [qfaWave,fourierman_wave_norm,EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs,sq_abs]

theorem qfaWave_subadd (x y : Space) :
    ‖qfaWave x‖ ≤ ‖qfaWave y‖ + ‖qfaWave (x-y)‖ := by
  simp only [qfaWave_norm,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ‖x‖ = ‖y+(x-y)‖ := by rw [add_comm,sub_add_cancel]
    _ ≤ ‖y‖+‖x-y‖ := norm_add_le _ _

def radialConstant3 : ℝ := 3 * volume.real (Metric.ball (0 : Space) 1)

def heatConstant3 (ν : ℝ) : ℝ :=
  Real.sqrt (radialConstant3 * (Real.sqrt (Real.pi / (2*(4*Real.pi^2*ν))) / 2))

/-- The actual native Fourier damping and the Fourierman wave have
exactly the same normalization. -/
theorem native_heat_eq_wave (ν t : ℝ) (ξ : Space) :
    wholeSpaceHeatFactor ν t ξ =
      Real.exp (-(ν*t*‖qfaWave ξ‖^2)) := by
  rw [wholeSpaceHeatFactor,qfaWave_norm]
  congr 1
  ring

/-- Same time scaling as weighted_slice_factor in FouriermanRestart;
exported here for arbitrary positive heat lags, not a contraction ball. -/
theorem qfa_heatConstant_scale (ν t : ℝ) (hν : 0 < ν) (ht : 0 < t) :
    t ^ (1/4 : ℝ) *
      Real.sqrt (radialConstant3 *
        (Real.sqrt (Real.pi / (2*(4*Real.pi^2*ν*t))) / 2)) =
      heatConstant3 ν := by
  have he : Real.pi / (2*(4*Real.pi^2*ν*t)) =
      (Real.pi / (2*(4*Real.pi^2*ν))) / t := by ring
  have h : t ^ (1/4 : ℝ) = Real.sqrt (Real.sqrt t) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
    norm_num
  rw [heatConstant3,h,← Real.sqrt_mul (Real.sqrt_nonneg _),he,
    Real.sqrt_div (by positivity)]
  congr 1
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- S01a, scalar norm admission for a finite first Fourier moment. -/
theorem qfa_heat_weighted_L1 {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (F : ComplexL2)
    (hQ : Integrable (fun ξ : Space => ‖ξ‖^2 * ‖F ξ‖^2) volume) :
    Integrable (fun ξ => wholeSpaceHeatFactor ν t ξ * ‖F ξ‖) volume ∧
    t ^ (1/4 : ℝ) * (∫ ξ, wholeSpaceHeatFactor ν t ξ * ‖F ξ‖) ≤
      heatConstant3 ν * Real.sqrt (∫ ξ, ‖ξ‖^2 * ‖F ξ‖^2) := by
  have h := fourierman_euclidean_heat_fourierL1
    (volume : Measure Space) (b := 4*Real.pi^2*ν*t) (by positivity)
    (F : Space → ComplexVector) (by simpa only [Space,finrank_euclideanSpace_fin,
      Nat.reduceSub] using hQ)
  have he : (fun ξ : Space => Real.exp (-(4*Real.pi^2*ν*t)*‖ξ‖^2)*‖F ξ‖) =
      fun ξ => wholeSpaceHeatFactor ν t ξ * ‖F ξ‖ := by
    funext ξ
    unfold wholeSpaceHeatFactor
    congr 2
    ring
  rw [he] at h
  have bd : (∫ ξ, wholeSpaceHeatFactor ν t ξ * ‖F ξ‖) ≤
      Real.sqrt (radialConstant3 * (Real.sqrt (Real.pi /
        (2*(4*Real.pi^2*ν*t))) / 2)) *
        Real.sqrt (∫ ξ, ‖ξ‖^2 * ‖F ξ‖^2) := by
    simpa only [radialConstant3,Space,finrank_euclideanSpace_fin,
      Nat.reduceSub,Nat.cast_ofNat] using h.2
  refine ⟨h.1,?_⟩
  calc
    _ ≤ t ^ (1/4 : ℝ) * _ := mul_le_mul_of_nonneg_left bd (by positivity)
    _ = _ := by rw [← mul_assoc,qfa_heatConstant_scale ν t hν ht]

/-- Initial H¹ free heat bound on the actual native Fourier datum. -/
theorem native_free_weighted_bound {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (d : PhysicalH1Sigma) :
    Integrable (fun ξ : Space => wholeSpaceHeatFactor ν t ξ *
      ‖realVelocityFourier (d.val 0) ξ‖) volume ∧
    t ^ (1/4 : ℝ) * (∫ ξ, wholeSpaceHeatFactor ν t ξ *
      ‖realVelocityFourier (d.val 0) ξ‖) ≤
      heatConstant3 ν *
        Real.sqrt (∫ ξ, ‖ξ‖^2 * ‖realVelocityFourier (d.val 0) ξ‖^2) := by
  exact qfa_heat_weighted_L1 hν ht _ (integrable_fourier_weighted
    (physicalH1Sigma_weakGradient d))

/-- Free Fourierman path exists on ANY finite horizon. No local
contraction-radius assumption is required for its linear part. -/
theorem native_fourierman_free_path {ν h : ℝ} (hν : 0 < ν)
    (d : PhysicalH1Sigma) :
    ∃ A : FouriermanPath h FourierL1,
      ∀ t : Ioc (0 : ℝ) h, ⇑(A t) =ᵐ[volume] fun ξ =>
        t.val ^ (1/4 : ℝ) •
          (Real.exp (-(ν*t.val*‖qfaWave ξ‖^2)) •
            realVelocityFourier (d.val 0) ξ) := by
  let f := realVelocityFourier (d.val 0)
  let M := heatConstant3 ν * Real.sqrt (∫ ξ : Space, ‖ξ‖^2 * ‖f ξ‖^2)
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨A,_,ha⟩ := fourierman_linear_path_of_heat_bound
    (h := h) (volume : Measure Space) (f : Space → ComplexVector)
    (Lp.stronglyMeasurable f).measurable (fun ξ => ‖qfaWave ξ‖)
    qfaWave_measurable.norm hν hM (by
      intro t ht
      simpa only [← native_heat_eq_wave] using native_free_weighted_bound hν ht d)
  exact ⟨A,ha⟩

/-- One spatial derivative gained from the first half of a heat lag.
This is the weighted moment for arbitrary kinetic L² forcing, not a
regularity hypothesis on that forcing. -/
theorem heat_first_moment {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (F : ComplexL2) :
    let H := wholeSpaceHeatFourier hν.le ht.le F
    Integrable (fun ξ : Space => ‖ξ‖^2 * ‖H ξ‖^2) volume ∧
    (∫ ξ : Space, ‖ξ‖^2 * ‖H ξ‖^2) ≤
      ((Real.sqrt (4*Real.pi^2*ν*t))⁻¹)^2 * ‖F‖^2 := by
  let H := wholeSpaceHeatFourier hν.le ht.le F
  let c := (Real.sqrt (4*Real.pi^2*ν*t))⁻¹
  have hF := integrable_norm_sq F
  have major := hF.const_mul (c^2)
  have hm : AEStronglyMeasurable (fun ξ : Space => ‖ξ‖^2 * ‖H ξ‖^2)
      volume := (continuous_norm.pow 2).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable H).norm.pow
  have bound : ∀ᵐ ξ ∂volume,
      ‖ξ‖^2 * ‖H ξ‖^2 ≤ c^2 * ‖F ξ‖^2 := by
    filter_upwards [wholeSpaceHeatFourier_ae hν.le ht.le F] with ξ hξ
    rw [hξ,norm_smul,Real.norm_of_nonneg (by unfold wholeSpaceHeatFactor; positivity)]
    have b := norm_mul_wholeSpaceHeatFactor_le hν ht ξ
    calc
      _ = (‖ξ‖*wholeSpaceHeatFactor ν t ξ)^2*‖F ξ‖^2 := by ring
      _ ≤ c^2*‖F ξ‖^2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by unfold wholeSpaceHeatFactor; positivity) b 2)
        (sq_nonneg _)
  have hi : Integrable (fun ξ : Space => ‖ξ‖^2 * ‖H ξ‖^2) volume :=
    major.mono' hm (bound.mono fun ξ hξ => by
      simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using hξ)
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ ξ : Space, c^2 * ‖F ξ‖^2 := integral_mono_ae hi major bound
    _ = _ := by rw [integral_const_mul,integral_norm_sq_eq_norm_sq]

/-- S01b. A heat lag maps L² forcing into Fourier L¹. Factor the
lag as two half steps to reuse S01a. The resulting lag cost is
exactly of order -3/4. -/
theorem heat_L2_to_L1 {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (F : ComplexL2) :
    Integrable (fun ξ : Space => wholeSpaceHeatFactor ν t ξ * ‖F ξ‖) volume ∧
    t^(1/4 : ℝ) * (∫ ξ : Space, wholeSpaceHeatFactor ν t ξ * ‖F ξ‖) ≤
      heatConstant3 (ν/2) * ((Real.sqrt (4*Real.pi^2*(ν/2)*t))⁻¹ * ‖F‖) := by
  have hv : 0 < ν/2 := half_pos hν
  let H := wholeSpaceHeatFourier hv.le ht.le F
  have m := heat_first_moment hv ht F
  have q := qfa_heat_weighted_L1 hv ht H m.1
  have eq : (fun ξ : Space => wholeSpaceHeatFactor (ν/2) t ξ * ‖H ξ‖) =ᵐ[volume]
      fun ξ => wholeSpaceHeatFactor ν t ξ * ‖F ξ‖ := by
    filter_upwards [wholeSpaceHeatFourier_ae hv.le ht.le F] with ξ hξ
    rw [hξ,norm_smul,Real.norm_of_nonneg (by unfold wholeSpaceHeatFactor; positivity),
      ← mul_assoc]
    unfold wholeSpaceHeatFactor
    rw [← Real.exp_add]
    congr 2
    ring
  refine ⟨q.1.congr eq,?_⟩
  rw [← integral_congr_ae eq]
  apply q.2.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have b := Real.sqrt_le_sqrt m.2
  simpa only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity :
    0 ≤ (Real.sqrt (4*Real.pi^2*(ν/2)*t))⁻¹),
    Real.sqrt_sq (norm_nonneg F)] using b

def forcingHeatConstant (ν : ℝ) : ℝ :=
  heatConstant3 (ν/2) * (Real.sqrt (4*Real.pi^2*(ν/2)))⁻¹

/-- Unweighted heat norm form for the time convolution majorant. -/
theorem heat_L2_to_L1_power {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (F : ComplexL2) :
    Integrable (fun ξ : Space => wholeSpaceHeatFactor ν t ξ • F ξ) volume ∧
    (∫ ξ : Space, ‖wholeSpaceHeatFactor ν t ξ • F ξ‖) ≤
      forcingHeatConstant ν * t^(-(3/4) : ℝ) * ‖F‖ := by
  obtain ⟨hi,hb⟩ := heat_L2_to_L1 hν ht F
  have point (ξ : Space) : ‖wholeSpaceHeatFactor ν t ξ • F ξ‖ =
      wholeSpaceHeatFactor ν t ξ * ‖F ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by unfold wholeSpaceHeatFactor; positivity)]
  have hm : AEStronglyMeasurable (fun ξ : Space =>
      wholeSpaceHeatFactor ν t ξ • F ξ) volume :=
    (show Continuous (wholeSpaceHeatFactor ν t) by unfold wholeSpaceHeatFactor; fun_prop)
      .aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  refine ⟨(integrable_norm_iff hm).1 (by simpa only [point] using hi),?_⟩
  simp_rw [point]
  have hp : 0 < t^(1/4 : ℝ) := Real.rpow_pos_of_pos ht _
  have hb' := (le_div_iff₀ hp).2 (by simpa only [mul_comm (t^(1/4 : ℝ))] using hb)
  refine hb'.trans_eq ?_
  have hroot : (Real.sqrt t)⁻¹ = t^(-(1/2) : ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_neg ht.le]
  have hquarter : (t^(1/4 : ℝ))⁻¹ = t^(-(1/4) : ℝ) :=
    (Real.rpow_neg ht.le _).symm
  have he : t^(-(3/4) : ℝ) =
      t^(-(1/2) : ℝ) * t^(-(1/4) : ℝ) := by
    rw [← Real.rpow_add ht]
    norm_num
  rw [Real.sqrt_mul (by positivity : 0 ≤ 4*Real.pi^2*(ν/2)),
    mul_inv_rev,hroot,div_eq_mul_inv,hquarter,forcingHeatConstant,he]
  ring

/-- The forcing time kernel is integrable and its integral is the
same unit-interval constant for every positive duration. This
reuses the existing native Duhamel power-integral endpoint. -/
theorem qfa_fourier_duhamel_kernel {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ => s^(-(1/4) : ℝ) *
      (t-s)^(-(3/4) : ℝ)) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, s^(-(1/4) : ℝ) * (t-s)^(-(3/4) : ℝ)) =
      ∫ z in (0 : ℝ)..1, z^(-(1/4) : ℝ) * (1-z)^(-(3/4) : ℝ) := by
  obtain ⟨hi,h⟩ := duhamel_power_integral ht
    (p := -(1/4 : ℝ)) (q := -(3/4 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨hi,by simpa using h⟩

theorem native_forcing_spectrum_bound {T s : ℝ} (x : PhysicalRestartPath T)
    (hs : s ∈ Ioc 0 T) :
    ‖realVelocityFourier (LerayMultiplier.realLeray (restartConvection x x s))‖ ≤
      (3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖x‖)*s^(-(1/4) : ℝ) := by
  change ‖(𝓕 (complexifyL2 (LerayMultiplier.realLeray
    (restartConvection x x s))) : ComplexL2)‖ ≤ _
  rw [Lp.norm_fourier_eq,complexifyL2_norm]
  exact (LerayMultiplier.norm_realLeray_le _).trans (norm_restartConvection_le x x hs)

/-- Vector version of the native Duhamel readout: no inference from
scalar mode bounds to a new solution is needed. -/
theorem mild_spectrum_duhamel_ae {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {t : ℝ} (ht : t ∈ Ioc 0 w.duration)
    {f : ℝ × Space → ComplexVector} (hm : Measurable f)
    (hf : MemLp f 2 ((volume.restrict (Ioc 0 w.duration)).prod volume))
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
      realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s))) :
    ⇑(realVelocityFourier (vel w t)) =ᵐ[volume] fun ξ =>
      wholeSpaceHeatFactor ν t ξ • realVelocityFourier (d.val 0) ξ -
        ∫ s in (0 : ℝ)..t, wholeSpaceHeatFactor ν (t-s) ξ • f (s,ξ) := by
  let t₀ : Icc (0 : ℝ) w.duration := ⟨t,ht.1.le,ht.2⟩
  let A := realVelocityFourier (d.val 0)
  let B := realVelocityFourier ((restartDuhamel hν w.path t).val 0)
  let L := realVelocityFourier.comp (graphCoordinate 0)
  have eq := congrArg (fun y : PhysicalRestartPath w.duration =>
    L (y.val.1 t₀)) w.mild
  change L (w.path.val.1 t₀) =
    L ((freeHeatRestartPath hν w.duration d).val.1 t₀ -
      restartDuhamel hν w.path t) at eq
  rw [map_sub] at eq
  have free : L ((freeHeatRestartPath hν w.duration d).val.1 t₀) =
      wholeSpaceHeatFourier hν.le ht.1.le A := by
    change (𝓕 (complexifyL2 (realWholeSpaceHeat hν.le
      (le_max_right t 0) (d.val 0))) : ComplexL2) = _
    rw [complexify_realWholeSpaceHeat,wholeSpaceHeat,fourier_fourierInv_eq]
    simp only [max_eq_left ht.1.le,A,realVelocityFourier]
  rw [free] at eq
  have hd := restart_duhamel_fourier_ae hν w.path ht.1 ht.2 hm hf hrep
  change realVelocityFourier ((restartWindowState w.path t).val 0) =ᵐ[volume] _
  rw [restartWindowState,dif_pos t₀.property]
  change ⇑(L (w.path.val.1 t₀)) =ᵐ[volume] _
  rw [eq]
  filter_upwards [Lp.coeFn_sub (wholeSpaceHeatFourier hν.le ht.1.le A) B,
    wholeSpaceHeatFourier_ae hν.le ht.1.le A,hd] with ξ hs ha hb
  simpa only [L,B,A,Pi.sub_apply,hs,ha,hb]

/-- S01c. The heat-damped native forcing has a genuine integrable
joint representative on every positive prefix. Fubini, not an
assumption about the L¹ velocity, provides the time-integrated spectrum. -/
theorem native_fourier_forcing_product_L1 {ν T t : ℝ} (hν : 0 < ν)
    (x : PhysicalRestartPath T) (ht : 0 < t) (htT : t ≤ T)
    {f : ℝ × Space → ComplexVector} (hm : Measurable f)
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
        realVelocityFourier (LerayMultiplier.realLeray (restartConvection x x s))) :
    let K := fun z : ℝ × Space => wholeSpaceHeatFactor ν (t-z.1) z.2 • f z
    let C := forcingHeatConstant ν * (3 * ‖physicalH1SigmaL6‖ * ‖x‖ * ‖x‖)
    Integrable K ((volume.restrict (Ioc 0 t)).prod volume) ∧
      (∫ z, ‖K z‖ ∂((volume.restrict (Ioc 0 t)).prod volume)) ≤
        C * ∫ s in (0 : ℝ)..1, s^(-(1/4) : ℝ) * (1-s)^(-(3/4) : ℝ) := by
  intro K C
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let B := fun s : ℝ => C * (s^(-(1/4) : ℝ) * (t-s)^(-(3/4) : ℝ))
  have hK : Measurable K := by
    dsimp [K,wholeSpaceHeatFactor]
    fun_prop
  have hB : Integrable B μ :=
    ((qfa_fourier_duhamel_kernel ht).1.const_mul C).1
  have rep := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc le_rfl htT) hrep
  have inside : ∀ᵐ s ∂μ, s ∈ Ioo (0 : ℝ) t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := t)),
      ae_restrict_of_ae (volume.ae_ne t)] with s hs hne
    exact ⟨hs.1,lt_of_le_of_ne hs.2 hne⟩
  have slices : ∀ᵐ s ∂μ, Integrable (fun ξ => K (s,ξ)) volume ∧
      (∫ ξ, ‖K (s,ξ)‖) ≤ B s := by
    filter_upwards [rep,inside] with s hrep' hs
    let F := realVelocityFourier (LerayMultiplier.realLeray (restartConvection x x s))
    obtain ⟨hi,hb⟩ := heat_L2_to_L1_power hν (sub_pos.mpr hs.2) F
    have eq : (fun ξ : Space => wholeSpaceHeatFactor ν (t-s) ξ • F ξ) =ᵐ[volume]
        fun ξ => K (s,ξ) := by
      filter_upwards [hrep'] with ξ he
      simp only [K]
      rw [he]
    refine ⟨hi.congr eq,?_⟩
    rw [← integral_congr_ae (eq.fun_comp norm)]
    apply hb.trans
    have hpos : 0 ≤ forcingHeatConstant ν * (t-s)^(-(3/4) : ℝ) := by
      unfold forcingHeatConstant heatConstant3
      positivity
    have b := mul_le_mul_of_nonneg_left
      (native_forcing_spectrum_bound x ⟨hs.1,hs.2.le.trans htT⟩) hpos
    exact b.trans_eq (by dsimp only [B,C]; ring)
  have hSlice : Integrable (fun s => ∫ ξ, ‖K (s,ξ)‖) μ := by
    apply hB.mono' hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [slices] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hs.2
  have hI : Integrable K (μ.prod volume) :=
    (integrable_prod_iff hK.aestronglyMeasurable).2
      ⟨slices.mono fun _ hs => hs.1,hSlice⟩
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI.norm]
  calc
    _ ≤ ∫ s, B s ∂μ := integral_mono_ae hSlice hB (slices.mono fun _ hs => hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ht.le]
      dsimp only [B]
      rw [intervalIntegral.integral_const_mul,(qfa_fourier_duhamel_kernel ht).2]

/-- Every positive slice of the ORIGINAL mild window is integrable
in frequency. The constant in the Duhamel part does not grow with t. -/
theorem native_mild_spectrum_L1 {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {t : ℝ} (ht : t ∈ Ioc 0 w.duration) :
    Integrable (⇑(realVelocityFourier (vel w t))) volume ∧
      (∫ ξ : Space, ‖realVelocityFourier (vel w t) ξ‖) ≤
        (∫ ξ : Space, wholeSpaceHeatFactor ν t ξ * ‖realVelocityFourier (d.val 0) ξ‖) +
        (forcingHeatConstant ν * (3 * ‖physicalH1SigmaL6‖ * ‖w.path‖ * ‖w.path‖)) *
          ∫ s in (0 : ℝ)..1, s^(-(1/4) : ℝ) * (1-s)^(-(3/4) : ℝ) := by
  obtain ⟨f,hm,hf,hrep⟩ := exists_restart_forcing_fourier w.path
  have rep : ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
        realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s)) :=
    hrep
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let K := fun z : ℝ × Space => wholeSpaceHeatFactor ν (t-z.1) z.2 • f z
  let J := fun ξ : Space => ∫ s in (0 : ℝ)..t, K (s,ξ)
  let A := fun ξ : Space => wholeSpaceHeatFactor ν t ξ • realVelocityFourier (d.val 0) ξ
  obtain ⟨hK,hbound⟩ := native_fourier_forcing_product_L1 hν w.path ht.1 ht.2 hm rep
  change Integrable K (μ.prod volume) at hK
  have hiJ : Integrable J volume := by
    simpa only [J,intervalIntegral.integral_of_le ht.1.le] using hK.integral_prod_right
  have hj : (∫ ξ, ‖J ξ‖) ≤ ∫ z, ‖K z‖ ∂(μ.prod volume) := by
    rw [integral_prod_symm _ hK.norm]
    apply integral_mono_ae hiJ.norm hK.norm.integral_prod_right
    exact .of_forall fun ξ => by
      rw [J,intervalIntegral.integral_of_le ht.1.le]
      exact norm_integral_le_integral_norm _
  have normA (ξ : Space) : ‖A ξ‖ =
      wholeSpaceHeatFactor ν t ξ * ‖realVelocityFourier (d.val 0) ξ‖ := by
    dsimp only [A]
    rw [norm_smul,Real.norm_of_nonneg (by unfold wholeSpaceHeatFactor; positivity)]
  have ha := native_free_weighted_bound hν ht.1 d
  have hmA : AEStronglyMeasurable A volume := by
    exact (show Continuous (wholeSpaceHeatFactor ν t) by unfold wholeSpaceHeatFactor; fun_prop)
      .aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hiA : Integrable A volume := (integrable_norm_iff hmA).1
    (by simpa only [normA] using ha.1)
  have eq : ⇑(realVelocityFourier (vel w t)) =ᵐ[volume] fun ξ => A ξ-J ξ :=
    mild_spectrum_duhamel_ae w ht hm hf rep
  refine ⟨(hiA.sub hiJ).congr eq.symm,?_⟩
  rw [integral_congr_ae (eq.fun_comp norm)]
  calc
    _ ≤ ∫ ξ, ‖A ξ‖+‖J ξ‖ := integral_mono_ae (hiA.sub hiJ).norm
      (hiA.norm.add hiJ.norm) (.of_forall fun ξ => norm_sub_le _ _)
    _ = (∫ ξ, ‖A ξ‖) + ∫ ξ, ‖J ξ‖ := integral_add hiA.norm hiJ.norm
    _ ≤ _ := by
      simp only [normA]
      exact add_le_add_left (hj.trans hbound) _

/-- S01 slice admission with one uniform weighted bound. The additional
positive-time L¹ continuity is recorded separately, so a bounded family
of slices is never confused with a FouriermanPath. -/
theorem native_mild_weighted_L1_bound {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0 : ℝ) w.duration,
      Integrable (⇑(realVelocityFourier (vel w t))) volume ∧
      t^(1/4 : ℝ) * (∫ ξ : Space, ‖realVelocityFourier (vel w t) ξ‖) ≤ B := by
  let C := (forcingHeatConstant ν * (3 * ‖physicalH1SigmaL6‖ * ‖w.path‖ * ‖w.path‖)) *
    ∫ s in (0 : ℝ)..1, s^(-(1/4) : ℝ) * (1-s)^(-(3/4) : ℝ)
  let M := heatConstant3 ν *
    Real.sqrt (∫ ξ : Space, ‖ξ‖^2 * ‖realVelocityFourier (d.val 0) ξ‖^2)
  have hM : 0 ≤ M := by dsimp [M,heatConstant3]; positivity
  refine ⟨M+w.duration^(1/4 : ℝ)*max 0 C,by positivity,?_⟩
  intro t ht
  obtain ⟨hi,hb⟩ := native_mild_spectrum_L1 w ht
  have hfree := (native_free_weighted_bound hν ht.1 d).2
  refine ⟨hi,?_⟩
  have h := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.1.le (1/4 : ℝ))
  have pow : t^(1/4 : ℝ) ≤ w.duration^(1/4 : ℝ) :=
    Real.rpow_le_rpow ht.1.le ht.2 (by norm_num)
  have hC : t^(1/4 : ℝ)*C ≤ w.duration^(1/4 : ℝ)*max 0 C :=
    (mul_le_mul_of_nonneg_left (le_max_right 0 C) (by positivity)).trans
      (mul_le_mul_of_nonneg_right pow (le_max_left _ _))
  change t^(1/4 : ℝ) * (∫ ξ : Space, ‖realVelocityFourier (vel w t) ξ‖) ≤ _
  dsimp only [C,M] at hC ⊢
  simp only [mul_add] at h
  linarith only [h,hfree,hC]

end
end AttackOnStokes.QFAEquivalence3.BottomUp
