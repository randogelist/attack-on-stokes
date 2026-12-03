import XRegular.QFASmoothingEdges
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! S01d: positive-time L¹ continuity of the actual native Fourier
amplitude. Use a quarter-order frequency moment to control the tails.
The heat cost for L² forcing becomes lag^(-7/8), still integrable.
No time-continuity of arbitrary representatives of L² is assumed.
All statements below are uncompiled proof candidates. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory FourierTransform MethbokeAddon.QuasiFeffermanA
open QFA.Representation QFA.Endpoints.Representation
open QFA.Endpoints.Agmon (ComplexVector ComplexL2)
open Mejor.Fourierman
open scoped FourierTransform ENNReal Interval Topology

noncomputable section

def quarterWeight (ξ : Space) : ℝ := ‖ξ‖ ^ (1/4 : ℝ)

theorem quarterWeight_nonneg (ξ : Space) : 0 ≤ quarterWeight ξ := by
  unfold quarterWeight
  positivity

theorem quarterWeight_continuous : Continuous quarterWeight := by
  unfold quarterWeight
  exact continuous_norm.rpow_const (fun _ => Or.inr (by norm_num))

def quarterHeatConstant (ν : ℝ) : ℝ :=
  ((Real.sqrt (4*Real.pi^2*(ν/2)))⁻¹)^(1/4 : ℝ)

def quarterForcingConstant (ν : ℝ) : ℝ :=
  quarterHeatConstant ν * forcingHeatConstant (ν/2)

theorem quarter_heat_factor {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (ξ : Space) :
    quarterWeight ξ * wholeSpaceHeatFactor ν t ξ ≤
      quarterHeatConstant ν * t^(-(1/8) : ℝ) *
        wholeSpaceHeatFactor (ν/2) t ξ := by
  let H := wholeSpaceHeatFactor (ν/2) t ξ
  have hp : 0 < H := Real.exp_pos _
  have h1 : H ≤ 1 := wholeSpaceHeatFactor_le_one (half_pos hν).le ht.le ξ
  have hpow : H ≤ H^(1/4 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hp h1 (show (1/4 : ℝ) ≤ 1 by norm_num))
  have split : wholeSpaceHeatFactor ν t ξ = H*H := by
    dsimp only [H,wholeSpaceHeatFactor]
    rw [← Real.exp_add]
    congr 1
    ring
  have hgain := norm_mul_wholeSpaceHeatFactor_le (half_pos hν) ht ξ
  have hscaled :
      ((Real.sqrt (4*Real.pi^2*(ν/2)*t))⁻¹)^(1/4 : ℝ) =
        quarterHeatConstant ν * t^(-(1/8) : ℝ) := by
    unfold quarterHeatConstant
    have root : ((Real.sqrt t)⁻¹)^(1/4 : ℝ) = t^(-(1/8) : ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg ht.le,← Real.rpow_mul ht.le]
      norm_num
    rw [Real.sqrt_mul (by positivity : 0 ≤ 4*Real.pi^2*(ν/2)),
      mul_inv_rev,Real.mul_rpow (by positivity) (by positivity),root]
    ring
  calc
    _ = (quarterWeight ξ * H)*H := by rw [split]; ring
    _ ≤ (quarterWeight ξ * H^(1/4 : ℝ))*H :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (quarterWeight_nonneg ξ)) hp.le
    _ = (‖ξ‖*H)^(1/4 : ℝ)*H := by
      rw [Real.mul_rpow (norm_nonneg _) hp.le,quarterWeight]
    _ ≤ ((Real.sqrt (4*Real.pi^2*(ν/2)*t))⁻¹)^(1/4 : ℝ)*H :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) hp.le) hgain
          (by norm_num)) hp.le
    _ = _ := by rw [hscaled]

/-- A quarter-order weighted Fourier L¹ estimate for arbitrary L²
forcing. The new exponent -7/8 is strictly above -1. -/
theorem heat_quarter_L2_to_L1 {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t)
    (F : ComplexL2) :
    Integrable (fun ξ : Space => quarterWeight ξ •
      (wholeSpaceHeatFactor ν t ξ • F ξ)) volume ∧
    (∫ ξ : Space, ‖quarterWeight ξ • (wholeSpaceHeatFactor ν t ξ • F ξ)‖) ≤
      quarterForcingConstant ν * t^(-(7/8) : ℝ) * ‖F‖ := by
  let C := quarterHeatConstant ν * t^(-(1/8) : ℝ)
  let A := fun ξ : Space => quarterWeight ξ • (wholeSpaceHeatFactor ν t ξ • F ξ)
  let K := fun ξ : Space => wholeSpaceHeatFactor (ν/2) t ξ • F ξ
  obtain ⟨hi,hb⟩ := heat_L2_to_L1_power (half_pos hν) ht F
  have hC : 0 ≤ C := by dsimp [C,quarterHeatConstant]; positivity
  have hm : AEStronglyMeasurable A volume := by
    apply quarterWeight_continuous.aestronglyMeasurable.smul
    exact (show Continuous (wholeSpaceHeatFactor ν t) by
      unfold wholeSpaceHeatFactor; fun_prop).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable F)
  have bd : ∀ ξ : Space, ‖A ξ‖ ≤ C*‖K ξ‖ := by
    intro ξ
    dsimp only [A,K]
    simp only [norm_smul,Real.norm_of_nonneg (quarterWeight_nonneg ξ),
      Real.norm_of_nonneg (show 0 ≤ wholeSpaceHeatFactor ν t ξ from (Real.exp_pos _).le),
      Real.norm_of_nonneg (show 0 ≤ wholeSpaceHeatFactor (ν/2) t ξ from (Real.exp_pos _).le),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quarter_heat_factor hν ht ξ) (norm_nonneg _)
  have major : Integrable (fun ξ => C*‖K ξ‖) volume := hi.norm.const_mul C
  have hA : Integrable A volume := major.mono' hm (.of_forall bd)
  refine ⟨hA,?_⟩
  calc
    _ ≤ ∫ ξ, C*‖K ξ‖ := integral_mono_ae hA.norm major (.of_forall bd)
    _ = C*(∫ ξ, ‖K ξ‖) := integral_const_mul _ _
    _ ≤ C*(forcingHeatConstant (ν/2)*t^(-(3/4) : ℝ)*‖F‖) :=
      mul_le_mul_of_nonneg_left hb hC
    _ = _ := by
      have he : t^(-(7/8) : ℝ) = t^(-(1/8) : ℝ)*t^(-(3/4) : ℝ) := by
        rw [← Real.rpow_add ht]
        norm_num
      rw [he,quarterForcingConstant]
      dsimp only [C]
      ring

/-- The extra moment remains integrable through the elapsed convolution.
Its time integral is t^(-1/8) times a fixed finite unit-interval
constant, not a uniform bound all the way to elapsed zero. -/
theorem quarter_duhamel_kernel {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ => s^(-(1/4) : ℝ)*(t-s)^(-(7/8) : ℝ)) volume 0 t ∧
    (∫ s in (0 : ℝ)..t, s^(-(1/4) : ℝ)*(t-s)^(-(7/8) : ℝ)) =
      t^(-(1/8) : ℝ) * ∫ z in (0 : ℝ)..1, z^(-(1/4) : ℝ)*(1-z)^(-(7/8) : ℝ) := by
  obtain ⟨hi,he⟩ := duhamel_power_integral ht
    (p := -(1/4 : ℝ)) (q := -(7/8 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨hi,by norm_num at he ⊢; exact he⟩

def quarterBeta : ℝ :=
  ∫ z in (0 : ℝ)..1, z^(-(1/4) : ℝ)*(1-z)^(-(7/8) : ℝ)

theorem quarterBeta_nonneg : 0 ≤ quarterBeta := by
  unfold quarterBeta
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro z hz
  exact mul_nonneg (Real.rpow_nonneg hz.1 _)
    (Real.rpow_nonneg (sub_nonneg.mpr hz.2) _)

theorem quarter_forcing_product {ν T t : ℝ} (hν : 0 < ν)
    (x : PhysicalRestartPath T) (ht : 0 < t) (htT : t ≤ T)
    {f : ℝ × Space → ComplexVector} (hm : Measurable f)
    (hrep : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
        realVelocityFourier (LerayMultiplier.realLeray (restartConvection x x s))) :
    let K := fun z : ℝ × Space => quarterWeight z.2 •
      (wholeSpaceHeatFactor ν (t-z.1) z.2 • f z)
    let C := quarterForcingConstant ν * (3*‖physicalH1SigmaL6‖*‖x‖*‖x‖)
    Integrable K ((volume.restrict (Ioc 0 t)).prod volume) ∧
      (∫ z, ‖K z‖ ∂((volume.restrict (Ioc 0 t)).prod volume)) ≤
        C * (t^(-(1/8) : ℝ)*quarterBeta) := by
  intro K C
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let B := fun s : ℝ => C*(s^(-(1/4) : ℝ)*(t-s)^(-(7/8) : ℝ))
  have hK : Measurable K := by
    dsimp [K,quarterWeight,wholeSpaceHeatFactor]
    fun_prop
  have hB : Integrable B μ := ((quarter_duhamel_kernel ht).1.const_mul C).1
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
    obtain ⟨hi,hb⟩ := heat_quarter_L2_to_L1 hν (sub_pos.mpr hs.2) F
    have eq : (fun ξ : Space => quarterWeight ξ •
        (wholeSpaceHeatFactor ν (t-s) ξ • F ξ)) =ᵐ[volume] fun ξ => K (s,ξ) := by
      filter_upwards [hrep'] with ξ he
      simp only [K]
      rw [he]
    refine ⟨hi.congr eq,?_⟩
    rw [← integral_congr_ae (eq.fun_comp norm)]
    apply hb.trans
    have hn : 0 ≤ quarterForcingConstant ν*(t-s)^(-(7/8) : ℝ) := by
      unfold quarterForcingConstant quarterHeatConstant forcingHeatConstant heatConstant3
      positivity
    have h := mul_le_mul_of_nonneg_left
      (native_forcing_spectrum_bound x ⟨hs.1,hs.2.le.trans htT⟩) hn
    exact h.trans_eq (by dsimp only [B,C]; ring)
  have hsI : Integrable (fun s => ∫ ξ, ‖K (s,ξ)‖) μ := by
    apply hB.mono' hK.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [slices] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hs.2
  have hI : Integrable K (μ.prod volume) :=
    (integrable_prod_iff hK.aestronglyMeasurable).2
      ⟨slices.mono fun _ hs => hs.1,hsI⟩
  refine ⟨hI,?_⟩
  rw [integral_prod _ hI.norm]
  calc
    _ ≤ ∫ s, B s ∂μ := integral_mono_ae hsI hB (slices.mono fun _ hs => hs.2)
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ht.le]
      dsimp only [B]
      rw [intervalIntegral.integral_const_mul,(quarter_duhamel_kernel ht).2,quarterBeta]

/-- Positive-time moment of the same original Fourier spectrum. -/
theorem native_mild_quarter_moment {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {t : ℝ} (ht : t ∈ Ioc 0 w.duration) :
    Integrable (fun ξ : Space => quarterWeight ξ • realVelocityFourier (vel w t) ξ) volume ∧
    (∫ ξ : Space, ‖quarterWeight ξ • realVelocityFourier (vel w t) ξ‖) ≤
      quarterForcingConstant ν*t^(-(7/8) : ℝ)*‖realVelocityFourier (d.val 0)‖ +
      (quarterForcingConstant ν*(3*‖physicalH1SigmaL6‖*‖w.path‖*‖w.path‖)) *
        (t^(-(1/8) : ℝ)*quarterBeta) := by
  obtain ⟨f,hm,hf,hrep⟩ := exists_restart_forcing_fourier w.path
  have rep : ∀ᵐ s ∂volume.restrict (Ioc 0 w.duration),
      (fun ξ => f (s,ξ)) =ᵐ[volume]
        realVelocityFourier (LerayMultiplier.realLeray (restartConvection w.path w.path s)) := hrep
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let K := fun z : ℝ × Space => quarterWeight z.2 •
    (wholeSpaceHeatFactor ν (t-z.1) z.2 • f z)
  let J := fun ξ : Space => ∫ s in (0 : ℝ)..t, K (s,ξ)
  let A := fun ξ : Space => quarterWeight ξ •
    (wholeSpaceHeatFactor ν t ξ • realVelocityFourier (d.val 0) ξ)
  obtain ⟨hK,hbound⟩ := quarter_forcing_product hν w.path ht.1 ht.2 hm rep
  change Integrable K (μ.prod volume) at hK
  have hiJ : Integrable J volume := by
    simpa only [J,intervalIntegral.integral_of_le ht.1.le] using hK.integral_prod_right
  have hj : (∫ ξ, ‖J ξ‖) ≤ ∫ z, ‖K z‖ ∂(μ.prod volume) := by
    rw [integral_prod_symm _ hK.norm]
    apply integral_mono_ae hiJ.norm hK.norm.integral_prod_right
    exact .of_forall fun ξ => by
      rw [J,intervalIntegral.integral_of_le ht.1.le]
      exact norm_integral_le_integral_norm _
  obtain ⟨hiA,ha⟩ := heat_quarter_L2_to_L1 hν ht.1 (realVelocityFourier (d.val 0))
  change Integrable A volume at hiA
  have eq : (fun ξ : Space => quarterWeight ξ • realVelocityFourier (vel w t) ξ)
      =ᵐ[volume] fun ξ => A ξ-J ξ := by
    filter_upwards [mild_spectrum_duhamel_ae w ht hm hf rep] with ξ hξ
    rw [hξ,smul_sub]
    dsimp only [A,J,K]
    rw [intervalIntegral.integral_smul]
  refine ⟨(hiA.sub hiJ).congr eq.symm,?_⟩
  rw [integral_congr_ae (eq.fun_comp norm)]
  calc
    _ ≤ ∫ ξ, ‖A ξ‖+‖J ξ‖ := integral_mono_ae (hiA.sub hiJ).norm
      (hiA.norm.add hiJ.norm) (.of_forall fun ξ => norm_sub_le _ _)
    _ = (∫ ξ, ‖A ξ‖) + ∫ ξ, ‖J ξ‖ := integral_add hiA.norm hiJ.norm
    _ ≤ _ := add_le_add ha (hj.trans hbound)

theorem native_mild_quarter_slab {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a w.duration,
      Integrable (fun ξ : Space => quarterWeight ξ * ‖realVelocityFourier (vel w t) ξ‖) volume ∧
      (∫ ξ : Space, quarterWeight ξ * ‖realVelocityFourier (vel w t) ξ‖) ≤ B := by
  let C := quarterForcingConstant ν
  let M := 3*‖physicalH1SigmaL6‖*‖w.path‖*‖w.path‖
  let B := C*a^(-(7/8) : ℝ)*‖realVelocityFourier (d.val 0)‖ +
    (C*M)*(a^(-(1/8) : ℝ)*quarterBeta)
  have hC : 0 ≤ C := by
    dsimp [C,quarterForcingConstant,quarterHeatConstant,forcingHeatConstant,heatConstant3]
    positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨B,?_,?_⟩
  · dsimp only [B]
    exact add_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg ha.le _)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hC hM) (mul_nonneg (Real.rpow_nonneg ha.le _) quarterBeta_nonneg))
  intro t ht
  obtain ⟨hi,hb⟩ := native_mild_quarter_moment w ⟨ha.trans_le ht.1,ht.2⟩
  have normEq (ξ : Space) : ‖quarterWeight ξ • realVelocityFourier (vel w t) ξ‖ =
      quarterWeight ξ * ‖realVelocityFourier (vel w t) ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (quarterWeight_nonneg ξ)]
  refine ⟨by simpa only [normEq] using hi.norm,?_⟩
  rw [← show (fun ξ : Space => ‖quarterWeight ξ • realVelocityFourier (vel w t) ξ‖) =
    (fun ξ => quarterWeight ξ * ‖realVelocityFourier (vel w t) ξ‖) from funext normEq]
  apply hb.trans
  change C*t^(-(7/8) : ℝ)*‖realVelocityFourier (d.val 0)‖ +
    (C*M)*(t^(-(1/8) : ℝ)*quarterBeta) ≤ B
  dsimp only [B]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha ht.1 (by norm_num)) hC)
      (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha ht.1 (by norm_num))
        quarterBeta_nonneg) (mul_nonneg hC hM)

/-- L¹ continuity criterion using a finite-volume low-frequency ball
and a uniform quarter-order moment on its complement. -/
theorem L1_difference_from_L2_and_moment
    (F G : ComplexL2) (u v : FourierL1)
    (hu : ⇑u =ᵐ[volume] F) (hv : ⇑v =ᵐ[volume] G)
    (hF : Integrable (fun ξ : Space => quarterWeight ξ * ‖F ξ‖) volume)
    (hG : Integrable (fun ξ : Space => quarterWeight ξ * ‖G ξ‖) volume)
    {R : ℝ} (hR : 0 < R) :
    ‖u-v‖ ≤
      Real.sqrt ((volume : Measure Space).real (Metric.closedBall 0 R))*‖F-G‖ +
      R^(-(1/4) : ℝ) * ((∫ ξ, quarterWeight ξ*‖F ξ‖) +
        ∫ ξ, quarterWeight ξ*‖G ξ‖) := by
  let S : Set Space := Metric.closedBall 0 R
  let μ : Measure Space := volume.restrict S
  let D := fun ξ : Space => ‖F ξ-G ξ‖
  have hDrep : (fun ξ => ‖(u-v) ξ‖) =ᵐ[volume] D := by
    filter_upwards [Lp.coeFn_sub u v,hu,hv] with ξ h hu' hv'
    simp only [D,h,Pi.sub_apply,hu',hv']
  have hd : Integrable D volume := (L1.integrable_coeFn (u-v)).norm.congr hDrep
  have hnorm : ‖u-v‖ = ∫ ξ, D ξ := by
    rw [L1.norm_eq_integral_norm,integral_congr_ae hDrep]
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_restrict.mpr
    first
    | exact (Metric.isCompact_closedBall (0 : Space) R).measure_lt_top
    | exact (isCompact_closedBall (0 : Space) R).measure_lt_top
  have hsub : D =ᵐ[volume] fun ξ => ‖(F-G) ξ‖ := by
    filter_upwards [Lp.coeFn_sub F G] with ξ h
    simp only [D,h,Pi.sub_apply]
  have low : (∫ ξ in S, D ξ) ≤
      Real.sqrt ((volume : Measure Space).real S)*‖F-G‖ := by
    rw [integral_congr_ae (ae_restrict_of_ae hsub)]
    have hL : MemLp (fun ξ => ‖(F-G) ξ‖) 2 μ :=
      ((Lp.memLp (F-G)).restrict S).norm
    have hOne : MemLp (fun _ : Space => (1 : ℝ)) 2 μ := memLp_const _
    have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
      (Eventually.of_forall fun ξ => norm_nonneg ((F-G) ξ))
      (Eventually.of_forall fun _ : Space => zero_le_one)
      (by simpa only [ENNReal.ofReal_ofNat] using hL)
      (by simpa only [ENNReal.ofReal_ofNat] using hOne)
    have hm : μ.real univ = (volume : Measure Space).real S := by
      simp [μ,Measure.real_def]
    have hsquare : (∫ ξ, ‖(F-G) ξ‖^2 ∂μ) ≤ ‖F-G‖^2 := by
      rw [← integral_norm_sq_eq_norm_sq]
      exact setIntegral_le_integral ((Lp.memLp (F-G)).integrable_norm_pow
        (p := 2) (by decide)) (.of_forall fun _ => sq_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have H' : (∫ ξ, ‖(F-G) ξ‖ ∂μ) ≤
        Real.sqrt (∫ ξ, ‖(F-G) ξ‖^2 ∂μ) *
          Real.sqrt ((volume : Measure Space).real S) := by
      simpa [Real.rpow_two,← Real.sqrt_eq_rpow,integral_const,smul_eq_mul,hm] using H
    exact H'.trans ((mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  let C := R^(-(1/4) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let J := fun ξ : Space => quarterWeight ξ*‖F ξ‖+quarterWeight ξ*‖G ξ‖
  have hJ : Integrable J volume := hF.add hG
  have hCJ : Integrable (fun ξ => C*J ξ) volume := hJ.const_mul C
  have point : ∀ ξ ∈ Sᶜ, D ξ ≤ C*J ξ := by
    intro ξ hξ
    have hrad : R ≤ ‖ξ‖ := by
      by_contra! h
      apply hξ
      simpa only [S,Metric.mem_closedBall,dist_zero_right] using h.le
    have hw : R^(1/4 : ℝ) ≤ quarterWeight ξ :=
      Real.rpow_le_rpow hR.le hrad (by norm_num)
    have hp : 0 < R^(1/4 : ℝ) := Real.rpow_pos_of_pos hR _
    have hc : 1 ≤ C*quarterWeight ξ := by
      dsimp only [C]
      rw [Real.rpow_neg hR.le,← div_eq_inv_mul]
      exact (le_div_iff₀ hp).2 (by simpa only [one_mul] using hw)
    calc
      _ ≤ ‖F ξ‖+‖G ξ‖ := norm_sub_le _ _
      _ ≤ (C*quarterWeight ξ)*(‖F ξ‖+‖G ξ‖) :=
        le_mul_of_one_le_left (add_nonneg (norm_nonneg _) (norm_nonneg _)) hc
      _ = _ := by dsimp [J]; ring
  have high : (∫ ξ in Sᶜ, D ξ) ≤
      C*((∫ ξ, quarterWeight ξ*‖F ξ‖)+∫ ξ, quarterWeight ξ*‖G ξ‖) := by
    calc
      _ ≤ ∫ ξ in Sᶜ, C*J ξ :=
        setIntegral_mono_on hd.integrableOn hCJ.integrableOn hS.compl point
      _ ≤ ∫ ξ, C*J ξ := setIntegral_le_integral hCJ
        (.of_forall fun ξ => mul_nonneg hC (add_nonneg
          (mul_nonneg (quarterWeight_nonneg ξ) (norm_nonneg _))
          (mul_nonneg (quarterWeight_nonneg ξ) (norm_nonneg _))))
      _ = _ := by rw [integral_const_mul,show (∫ ξ, J ξ) = _ from integral_add hF hG]
  rw [hnorm,← integral_add_compl hS hd]
  exact add_le_add low high

/-- S01d. On every positive window the actual Fourier L¹ amplitude
is continuous, by native L² continuity and the uniform moment bound.
No new mild path or pointwise-in-time representative is chosen. -/
theorem edge_S01Continuity : S01Continuity := by
  intro ν hν d w
  let F := fun t => realVelocityFourier (vel w t)
  have hF : ContinuousOn F (Icc 0 w.duration) :=
    realVelocityFourier.continuous.comp_continuousOn
      ((graphCoordinate 0).continuous.comp_continuousOn (state_continuousOn w))
  intro t ht
  let a := t/2
  have ha : 0 < a := half_pos ht.1
  have hat : a < t := by dsimp [a]; linarith only [ht.1]
  obtain ⟨B,hB,bound⟩ := native_mild_quarter_slab w ha
  have htS : t ∈ Icc a w.duration := ⟨hat.le,ht.2⟩
  have mem : ∀ᶠ s in 𝓝[Ioc (0 : ℝ) w.duration] t, s ∈ Icc a w.duration := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with s hs ha'
    exact ⟨ha'.le,hs.2⟩
  have hcont : Tendsto F (𝓝[Ioc (0 : ℝ) w.duration] t) (𝓝 (F t)) :=
    (hF t ⟨ht.1.le,ht.2⟩).tendsto.mono_left
      (nhdsWithin_mono _ Ioc_subset_Icc_self)
  change Tendsto (nativeFourierAmplitude w) (𝓝[Ioc (0 : ℝ) w.duration] t)
    (𝓝 (nativeFourierAmplitude w t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := 1+4*B/ε
  have hb : 0 < b := by dsimp [b]; positivity
  let R := b^4
  have hR : 0 < R := pow_pos hb _
  have hroot : R^(1/4 : ℝ) = b := by
    dsimp only [R]
    rw [← Real.rpow_natCast_mul hb.le]
    norm_num
  have small : R^(-(1/4) : ℝ)*(B+B) < ε/2 := by
    rw [Real.rpow_neg hR.le,hroot,← div_eq_inv_mul]
    apply (div_lt_iff₀ hb).2
    dsimp only [b]
    field_simp [hε.ne']
    nlinarith only [sq_pos_of_pos hε]
  let C := Real.sqrt ((volume : Measure Space).real (Metric.closedBall 0 R))
  have low : Tendsto (fun s => C*‖F s-F t‖)
      (𝓝[Ioc (0 : ℝ) w.duration] t) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      ((hcont.sub_const (F t)).norm.const_mul C)
  filter_upwards [mem,self_mem_nhdsWithin,low.eventually_lt_const (half_pos hε)] with s hs hs' hlo
  have diff := L1_difference_from_L2_and_moment (F s) (F t)
    (nativeFourierAmplitude w s) (nativeFourierAmplitude w t)
    (nativeFourierAmplitude_ae w hs') (nativeFourierAmplitude_ae w ht)
    (bound s hs).1 (bound t htS).1 hR
  have high := mul_le_mul_of_nonneg_left (add_le_add (bound s hs).2 (bound t htS).2)
    (Real.rpow_nonneg hR.le _)
  rw [dist_eq_norm]
  exact diff.trans_lt (by change C*‖F s-F t‖ + _ < ε; linarith only [hlo,high,small])

/-- The complete S01 output: bounded continuous weighted path of
the original native Fourier amplitude, without a new continuity premise. -/
theorem edge_S01 {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : Nonempty (NativeFourierWindow w) :=
  edge_S01_of_continuity w (edge_S01Continuity ν hν d w)

end
end AttackOnStokes.QFAEquivalence3.BottomUp
