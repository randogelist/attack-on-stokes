import QFASafeH1Restart.HeatModeEnergy
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

set_option autoImplicit false

namespace MethbokeAddon.QuasiFeffermanA

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A strongly measurable family of spatial L² classes has a jointly measurable
representative. Each parameter value has its own spatial null set. -/
theorem exists_measurable_L2_family {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure Y}
    {F : X → Lp E 2 ν} (hF : StronglyMeasurable F) :
    ∃ f : X × Y → E, Measurable f ∧ ∀ t, (fun y => f (t,y)) =ᵐ[ν] F t := by
  classical
  let S := hF.approx
  have mS (j : ℕ) : Measurable (fun z : X × Y => S j z.1 z.2) := by
    let I := {v // v ∈ (S j).range}
    letI : MeasurableSpace I := ⊤
    letI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    let sel := fun t => (⟨S j t, (S j).mem_range_self t⟩ : I)
    have hsel : Measurable sel := measurable_to_countable' (fun v => by
      have hf : sel ⁻¹' {v} = (S j) ⁻¹' {v.val} := by
        ext t
        exact Subtype.ext_iff
      rw [hf]
      exact (S j).measurableSet_fiber v.val)
    have m : Measurable (fun z : I × Y => z.1.val z.2) :=
      measurable_from_prod_countable_right (fun v => (Lp.stronglyMeasurable v.val).measurable)
    exact m.comp ((hsel.comp measurable_fst).prodMk measurable_snd)
  let ε := fun n : ℕ => (1/2 : ℝ)^n
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have ex (n : ℕ) (t : X) : ∃ j, dist (S j t) (F t) < ε n :=
    ((Metric.tendsto_nhds.mp (hF.tendsto_approx t) _ (hε n))).exists
  let N := fun n t => Nat.find (ex n t)
  let q := fun n t => S (N n t) t
  have mq (n : ℕ) : Measurable (fun z : X × Y => q n z.1 z.2) := by
    have mN : Measurable (N n) := measurable_find (ex n) (fun j =>
      measurableSet_lt (((S j).stronglyMeasurable.dist hF).measurable) measurable_const)
    have m : Measurable (fun z : (X × Y) × ℕ => S z.2 z.1.1 z.1.2) :=
      measurable_from_prod_countable_left mS
    exact m.comp (measurable_id.prodMk (mN.comp measurable_fst))
  let f := fun z : X × Y => limUnder atTop (fun n => q n z.1 z.2)
  refine ⟨f, (StronglyMeasurable.limUnder (fun n => (mq n).stronglyMeasurable)).measurable, ?_⟩
  intro t
  let H := fun n => q n t - F t
  have hsum : Summable (fun n => ‖H n‖) :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => by
        simpa only [H, ← dist_eq_norm] using (Nat.find_spec (ex n t)).le)
  have he : ∑' n, eLpNorm (H n) 2 ν ≠ ∞ := by
    simpa only [← Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.2 hsum
  have hpoint := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    (fun n => (Lp.stronglyMeasurable (H n)).aestronglyMeasurable) he
  filter_upwards [hpoint, ae_all_iff.2 (fun n => Lp.coeFn_sub (q n t) (F t))] with y hy hdiff
  apply Tendsto.limUnder_eq
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [H, hdiff, Pi.sub_apply] using hy.tendsto_atTop_zero

/-- Square-integrable Bochner families lift to the product L² space, with the
representative identified in each spatial fiber for almost every time. -/
theorem exists_product_L2_family {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {F : X → Lp E 2 ν} (hF : MemLp F 2 μ) :
    ∃ f : X × Y → E, Measurable f ∧ MemLp f 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, (fun y => f (t,y)) =ᵐ[ν] F t := by
  obtain ⟨f, hf, he⟩ := exists_measurable_L2_family hF.aestronglyMeasurable.stronglyMeasurable_mk
  have hrep : ∀ᵐ t ∂μ, (fun y => f (t,y)) =ᵐ[ν] F t := by
    filter_upwards [hF.aestronglyMeasurable.ae_eq_mk] with t ht
    simpa only [ht] using he t
  refine ⟨f, hf, (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2 ?_, hrep⟩
  have hnorm (u : Lp E 2 ν) : ‖u‖^2 = ∫ y, ‖u y‖^2 ∂ν := by
    rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.memLp u)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
    rw [inv_eq_one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  have hm : Measurable (fun z => ‖f z‖^2) := hf.norm.pow_const 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · filter_upwards [hrep] with t ht
    have h := (memLp_congr_ae ht).2 (Lp.memLp (F t))
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  · apply ((memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF).congr
    filter_upwards [hrep] with t ht
    rw [hnorm]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    simp only [hy, Real.norm_of_nonneg (sq_nonneg _)]

open QFA.Representation QFA.Endpoints.Representation QFA.Endpoints.Agmon
open FourierTransform LerayMultiplier
open scoped FourierTransform

/-- The actual projected restart convection has a jointly measurable,
square-integrable Fourier representative in time and frequency. -/
theorem exists_restart_forcing_fourier {T : ℝ} (v : PhysicalRestartPath T) :
    ∃ f : ℝ × Space → ComplexVector, Measurable f ∧
      MemLp f 2 ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), (fun ξ => f (t,ξ)) =ᵐ[volume]
        ⇑(𝓕 (complexifyL2 (realLeray (restartConvection v v t))) : ComplexL2) := by
  let F := fun t => (𝓕 (complexifyL2 (realLeray (restartConvection v v t))) : ComplexL2)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let A := 3 * ‖physicalH1SigmaL6‖ * ‖v‖ * ‖v‖
  have hc : ContinuousOn F (Ioc 0 T) :=
    ((Lp.fourierTransformₗᵢ Space ComplexVector).continuous.comp
      (complexifyL2LI.continuous.comp realLerayCLM.continuous)).comp_continuousOn
        (continuousOn_restartConvection v v)
  have hm : AEStronglyMeasurable F μ :=
    hc.aestronglyMeasurable_of_isSeparable measurableSet_Ioc (.of_separableSpace _)
  have hp : IntervalIntegrable (fun s : ℝ => s^(-(1/2) : ℝ)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hsq : AEStronglyMeasurable (fun s => ‖F s‖^2) μ :=
    (show Continuous (fun r : ℝ => r^2) from continuous_id.pow 2).comp_aestronglyMeasurable hm.norm
  apply exists_product_L2_family (F := F)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  apply (hp.const_mul (A^2)).1.mono' hsq
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht
  have hFF : ‖F t‖ ≤ ‖restartConvection v v t‖ := by
    change ‖𝓕 (complexifyL2 (realLeray _))‖ ≤ _
    rw [Lp.norm_fourier_eq, complexifyL2_norm]
    exact norm_realLeray_le _
  have hb : ‖F t‖ ≤ A * t^(-(1/4) : ℝ) := hFF.trans (norm_restartConvection_le v v ht)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (A * t^(-(1/4) : ℝ))^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast ht.1.le,
        show (-(1/4) : ℝ) * (2 : ℕ) = -(1/2) by norm_num]

end MethbokeAddon.QuasiFeffermanA
