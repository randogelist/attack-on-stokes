import MasterPackage.WeilDigammaSeriesV43_uncompiled
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilArchimedeanTailV43

open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open WeilFiniteKernelStabilityV42
open WeilFiniteNumericalPacketV42
open WeilDigammaSeriesV43

/-!
SOURCE ONLY — UNCOMPILED.
From the classical real digamma expansion and its V43 rational bounds,
derive continuity, integrability, and an explicit exterior integral
radius for the actual V42 correction. No new tail estimate is assumed.
-/

theorem realDigamma_even (hD : DigammaPartialFraction) (t : ℝ) :
    realDigamma (-t)=realDigamma t := by
  have he : digammaTerm (-t)=digammaTerm t := by
    funext k
    unfold digammaTerm
    rw [show (-t/2)^2=(t/2)^2 by ring]
  have hs := (hD (-t)).tsum_eq
  rw [he,(hD t).tsum_eq] at hs
  linarith

theorem realDigamma_continuous (hD : DigammaPartialFraction) :
    Continuous realDigamma := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.2
  intro ε hε
  let H := |t|+1
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨min 1 (ε/(33*H+1)),by positivity,?_⟩
  intro u hu
  rw [Real.dist_eq] at hu ⊢
  have hu1 := hu.trans_le (min_le_left _ _)
  have huH : |u| ≤ H := by
    have hh := abs_add_le (u-t) t
    rw [sub_add_cancel] at hh
    dsimp [H]
    linarith
  have htH : |t| ≤ H := by dsimp [H]; linarith
  have h := REAL_DIGAMMA_COMPACT_LIPSCHITZ hD H u t huH htH
  have he := (lt_div_iff₀ (show 0<33*H+1 by positivity)).mp
    (hu.trans_le (min_le_right _ _))
  exact h.trans_lt (by nlinarith only [he,abs_nonneg (u-t)])

theorem archimedeanIntegrand_continuous (hD : DigammaPartialFraction) (n : ℕ) :
    Continuous (archimedeanIntegrand n) :=
  (realTest_continuous n).mul (realDigamma_continuous hD)

theorem archimedeanIntegrand_even (hD : DigammaPartialFraction) (n : ℕ) (t : ℝ) :
    archimedeanIntegrand n (-t)=archimedeanIntegrand n t := by
  change realTest n (-t)*realDigamma (-t)=realTest n t*realDigamma t
  rw [realDigamma_even hD]
  unfold realTest
  rw [show isolationRadius n*(-t)/2=-(isolationRadius n*t/2) by ring,
    show frequency n*(-t)=-(frequency n*t) by ring,Real.sinc_neg,Real.cos_neg]

def archTailMajorant (t : ℝ) : ℝ := (12+Real.log (3*t))/t^2

def archTailPrimitive (t : ℝ) : ℝ := (13+Real.log (3*t))/t

/-- An elementary antiderivative of the exterior majorant. -/
theorem archTailPrimitive_neg_derivative (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => -archTailPrimitive x) (archTailMajorant t) t := by
  have hlog : HasDerivAt (fun x : ℝ => Real.log (3*x)) (1/t) t := by
    have h := (Real.hasDerivAt_log (show 3*t≠0 by positivity)).comp t
      ((hasDerivAt_id t).const_mul (3 : ℝ))
    convert h using 1
    field_simp [ht.ne'] <;> ring
  have h := (((hasDerivAt_const t (13 : ℝ)).add hlog).div
    (hasDerivAt_id t) ht.ne').neg
  convert h using 1
  unfold archTailMajorant
  field_simp [ht.ne'] <;> ring

theorem archTailPrimitive_tends_zero :
    Tendsto archTailPrimitive atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => Real.log t/t) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (Real.isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
  have hc := (tendsto_inv_atTop_zero :
    Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul (13+Real.log 3)
  have he : (fun t : ℝ => (13+Real.log 3)*t⁻¹+Real.log t/t)
      =ᶠ[atTop] archTailPrimitive := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold archTailPrimitive
    rw [Real.log_mul (by norm_num) ht.ne']
    ring
  simpa only [mul_zero,zero_add] using (hc.add hlog).congr' he

theorem archTailMajorant_nonneg {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ archTailMajorant t := by
  unfold archTailMajorant
  have hlog : 0 ≤ Real.log (3*t) := Real.log_nonneg (by linarith)
  positivity

theorem archTailMajorant_integrable (H : ℝ) (hH : 1 ≤ H) :
    IntegrableOn archTailMajorant (Set.Ioi H) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun t ht => archTailPrimitive_neg_derivative t (by linarith [ht.out]))
    (fun t ht => archTailMajorant_nonneg (hH.trans ht.out.le))
    (by simpa only [neg_zero] using archTailPrimitive_tends_zero.neg)

theorem ARCH_TAIL_MAJORANT_INTEGRAL (H : ℝ) (hH : 1 ≤ H) :
    (∫ t in Set.Ioi H, archTailMajorant t)=archTailPrimitive H := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t (ht : t ∈ Set.Ici H) =>
      archTailPrimitive_neg_derivative t (by linarith [ht.out]))
    (fun t (ht : t ∈ Set.Ioi H) => archTailMajorant_nonneg (hH.trans ht.out.le))
    (show Tendsto (fun t => -archTailPrimitive t) atTop (𝓝 0) by
      simpa only [neg_zero] using archTailPrimitive_tends_zero.neg)
  simpa only [zero_sub,neg_neg] using h

/-- Positive exterior pointwise domination by the integrable majorant. -/
theorem ARCH_INTEGRAND_EXTERIOR_BOUND
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : 1 ≤ t) :
    |archimedeanIntegrand n t| ≤ envelope n*archTailMajorant t := by
  have ht0 : 0 < t := by linarith
  have hD' := REAL_DIGAMMA_LOG_ENVELOPE hD t
  have hlog := Real.log_le_log (show 0<2+t by linarith)
    (show 2+t≤3*t by linarith)
  rw [abs_of_nonneg ht0.le] at hD'
  have hD'' : |realDigamma t| ≤ 12+Real.log (3*t) := by linarith
  have he := envelope_nonneg hn
  have hmajor : 0 ≤ 12+Real.log (3*t) := by
    have hl := Real.log_nonneg (show 1≤3*t by linarith)
    linarith
  change |realTest n t*realDigamma t| ≤ _
  rw [abs_mul]
  calc
    _ ≤ (envelope n/(1+t^2))*(12+Real.log (3*t)) :=
      mul_le_mul (REAL_TEST_RESOLVENT_BOUND hn t) hD'' (abs_nonneg _)
        (by positivity)
    _ ≤ (envelope n/t^2)*(12+Real.log (3*t)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left he (by positivity) (by linarith)) hmajor
    _ = _ := by unfold archTailMajorant; ring

theorem archIntegrand_posTail_integrable
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 1 ≤ H) :
    IntegrableOn (archimedeanIntegrand n) (Set.Ioi H) := by
  have h := (archTailMajorant_integrable H hH).const_mul (envelope n)
  apply h.mono' (archimedeanIntegrand_continuous hD n).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).2
  exact Eventually.of_forall (fun t ht => by
    rw [Real.norm_eq_abs]
    exact ARCH_INTEGRAND_EXTERIOR_BOUND hD n hn t (hH.trans ht.out.le))

theorem ARCH_POSITIVE_TAIL_BOUND
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 1 ≤ H) :
    |∫ t in Set.Ioi H, archimedeanIntegrand n t| ≤ envelope n*archTailPrimitive H := by
  have h := (archTailMajorant_integrable H hH).const_mul (envelope n)
  have hb : ∀ᵐ t ∂volume.restrict (Set.Ioi H),
      ‖archimedeanIntegrand n t‖ ≤ envelope n*archTailMajorant t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs]
      exact ARCH_INTEGRAND_EXTERIOR_BOUND hD n hn t (hH.trans ht.out.le)))
  have hb' := norm_integral_le_of_norm_le h hb
  rw [integral_const_mul,ARCH_TAIL_MAJORANT_INTEGRAL H hH] at hb'
  simpa only [Real.norm_eq_abs] using hb'

/-- Transfer integrability to the negative tail by reflection. -/
theorem archIntegrand_negTail_integrable
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 1 ≤ H) :
    IntegrableOn (archimedeanIntegrand n) (Set.Iio (-H)) := by
  have A : MeasurableEmbedding (fun t : ℝ => -t) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have h := A.integrableOn_map_iff (f := archimedeanIntegrand n)
    (μ := volume) (s := Set.Ioi H)
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h
  have he : (fun t : ℝ => -t) ⁻¹' Set.Ioi H=Set.Iio (-H) := by
    ext t
    change H < -t ↔ t < -H
    linarith
  have hf : archimedeanIntegrand n ∘ (fun t : ℝ => -t)=archimedeanIntegrand n :=
    funext (archimedeanIntegrand_even hD n)
  rw [he,hf] at h
  exact h.mp (archIntegrand_posTail_integrable hD n hn H hH)

theorem ARCH_INTEGRAND_INTEGRABLE
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) :
    Integrable (archimedeanIntegrand n) := by
  have hl := archIntegrand_negTail_integrable hD n hn 1 (by norm_num)
  have hr := archIntegrand_posTail_integrable hD n hn 1 (by norm_num)
  have hc : IntegrableOn (archimedeanIntegrand n) (Set.Icc (-1) 1) :=
    integrableOn_Icc_iff_integrableOn_Ioc.mpr
      ((archimedeanIntegrand_continuous hD n).intervalIntegrable (-1) 1).1
  have he : (Set.Icc (-1 : ℝ) 1 ∪ Set.Iio (-1)) ∪ Set.Ioi 1=Set.univ := by
    ext t
    simp only [Set.mem_union,Set.mem_Icc,Set.mem_Iio,Set.mem_Ioi,Set.mem_univ,iff_true]
    rcases lt_or_ge t (-1) with h|h
    · exact Or.inl (Or.inr h)
    · rcases le_or_gt t 1 with h'|h'
      · exact Or.inl (Or.inl ⟨h,h'⟩)
      · exact Or.inr h'
  exact integrableOn_univ.mp (he ▸ (hc.union hl).union hr)

theorem arch_negative_tail_eq_positive
    (hD : DigammaPartialFraction) (n : ℕ) (H : ℝ) :
    (∫ t in Set.Iio (-H), archimedeanIntegrand n t)=
      ∫ t in Set.Ioi H, archimedeanIntegrand n t := by
  have h := integral_comp_neg_Iic (-H) (archimedeanIntegrand n)
  simp_rw [archimedeanIntegrand_even hD n,neg_neg,integral_Iic_eq_integral_Iio] at h
  exact h

/-- Full exterior integral enclosure, with no unspecified integral tail. -/
theorem ARCHIMEDEAN_INTEGRAL_TRUNCATION_ERROR
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 1 ≤ H) :
    |(∫ t : ℝ, archimedeanIntegrand n t)-
      (∫ t in -H..H, archimedeanIntegrand n t)| ≤
        2*envelope n*(13+Real.log (3*H))/H := by
  have hi := ARCH_INTEGRAND_INTEGRABLE hD n hn
  have hcompl : (Set.Icc (-H) H)ᶜ=Set.Iio (-H) ∪ Set.Ioi H := by
    ext t
    simp only [Set.mem_compl_iff,Set.mem_Icc,Set.mem_union,Set.mem_Iio,Set.mem_Ioi,
      not_and_or,not_le]
  have hdis : Disjoint (Set.Iio (-H)) (Set.Ioi H) := by
    apply Set.disjoint_left.2
    intro t ht hu
    exact (by linarith [ht.out,hu.out] : False)
  have hsplit := integral_add_compl (s := Set.Icc (-H) H) measurableSet_Icc hi
  rw [hcompl,setIntegral_union hdis measurableSet_Ioi hi.integrableOn hi.integrableOn,
    arch_negative_tail_eq_positive hD n H,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -H≤H by linarith)] at hsplit
  have he : (∫ t : ℝ, archimedeanIntegrand n t)-
      (∫ t in -H..H, archimedeanIntegrand n t) =
      2*(∫ t in Set.Ioi H, archimedeanIntegrand n t) := by linarith
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ)≤2)]
  have h := mul_le_mul_of_nonneg_left
    (ARCH_POSITIVE_TAIL_BOUND hD n hn H hH) (by norm_num : (0 : ℝ)≤2)
  unfold archTailPrimitive at h
  exact h.trans_eq (by ring)

end MasterPackage.WeilArchimedeanTailV43

#print axioms MasterPackage.WeilArchimedeanTailV43.realDigamma_continuous
#print axioms MasterPackage.WeilArchimedeanTailV43.ARCH_TAIL_MAJORANT_INTEGRAL
#print axioms MasterPackage.WeilArchimedeanTailV43.ARCH_INTEGRAND_INTEGRABLE
#print axioms MasterPackage.WeilArchimedeanTailV43.ARCHIMEDEAN_INTEGRAL_TRUNCATION_ERROR
