import Spine.Bridges.DimensionalGGHMMSM
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Borel measurability of the exact MMSM physical Sobolev charges

The periodic Fourier coefficients are continuous on the physical energy
space. The countable weighted squared sum is Borel (including infinity).
On the whole space, Fatou applied to a subsequence converging almost
everywhere proves lower semicontinuity of the weighted Plancherel moment.

This module does not claim that a higher Sobolev norm is continuous on
L², or that a general weak-path family has a measurable selection.
No existence, regularity, or probability-one assumption is required.
Source candidate only; native compilation is pending.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology FourierTransform
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

section Weighted

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    (μ : Measure A)

/-- Extended-valued moment on the physical L² class; infinity is not
discarded. -/
def weightedSq (w : A → ℝ) (u : Lp E 2 μ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (w x * ‖u x‖^2) ∂μ

/-- An L² limit of a sequence with uniformly bounded weighted moments
has the same moment bound, by convergence in measure, a pointwise-a.e.
subsequence, and Fatou's lemma. -/
theorem weightedSq_lowerSemicontinuous (w : A → ℝ) (hw : Measurable w) :
    LowerSemicontinuous (weightedSq (E:=E) μ w) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro u f hu hf
  have hn : Tendsto (fun j : ℕ => eLpNorm (⇑(u j) - ⇑f) 2 μ) atTop (𝓝 0) := by
    simpa only [Lp.edist_def] using (tendsto_iff_edist_tendsto_zero.mp hf)
  have hc : TendstoInMeasure μ (fun j : ℕ => ⇑(u j)) atTop ⇑f :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun j => (u j).aestronglyMeasurable) f.aestronglyMeasurable hn
  obtain ⟨ns, _, hAE⟩ := hc.exists_seq_tendsto_ae
  let g (j : ℕ) (x : A) : ℝ≥0∞ := ENNReal.ofReal (w x * ‖u (ns j) x‖^2)
  have hm (j : ℕ) : AEMeasurable (g j) μ :=
    (hw.aemeasurable.mul ((u (ns j)).aestronglyMeasurable.norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have hlim : ∀ᵐ x ∂μ,
      liminf (fun j : ℕ => g j x) atTop = ENNReal.ofReal (w x * ‖f x‖^2) := by
    filter_upwards [hAE] with x hx
    have H : Continuous (fun y : E => ENNReal.ofReal (w x * ‖y‖^2)) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
    exact ((H.continuousAt.tendsto.comp hx)).liminf_eq
  change weightedSq μ w f ≤ c
  calc
    weightedSq μ w f = ∫⁻ x, liminf (fun j : ℕ => g j x) atTop ∂μ :=
      lintegral_congr_ae hlim.symm
    _ ≤ liminf (fun j : ℕ => ∫⁻ x, g j x ∂μ) atTop :=
      lintegral_liminf_le' hm
    _ ≤ c := liminf_le_of_frequently_le (Frequently.of_forall fun j => hu (ns j))

end Weighted

/-- The actual L² Fourier transform used by MMSM is continuous. -/
theorem wholeFourier_continuous (d : ℕ) : Continuous (wholeFourier d) :=
  (Lp.fourierTransformₗᵢ (Vec d) (EuclideanSpace ℂ (Fin d))).continuous.comp
    ((complexify d).compLpL 2 volume).continuous

/-- No continuity of the unbounded weighted moment is presumed. -/
theorem wholeSq_lowerSemicontinuous (d m : ℕ) : LowerSemicontinuous (wholeSq d m) := by
  let w (ξ : Vec d) : ℝ := (2 * Real.pi * ‖ξ‖)^m
  have hw : Measurable w := (continuous_const.mul continuous_norm).pow m |>.measurable
  have h := weightedSq_lowerSemicontinuous
    (E:=EuclideanSpace ℂ (Fin d)) (volume : Measure (Vec d)) w hw
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  exact (h.isClosed_preimage c).preimage (wholeFourier_continuous d)

theorem wholeSq_measurable (d m : ℕ)
    [MeasurableSpace (Field (euclidean d))] [OpensMeasurableSpace (Field (euclidean d))] :
    Measurable (wholeSq d m) := (wholeSq_lowerSemicontinuous d m).measurable

section Periodic

/-- Every periodic coefficient in the native Haar normalization is
Lipschitz in the physical L² norm. -/
theorem torusFourier_continuous (d : ℕ) (k : Fin d → ℤ) :
    Continuous (fun a : Field (periodic d) => torusFourier d a k) := by
  let μ := (periodic d).μ
  letI : IsProbabilityMeasure μ := by
    dsimp [μ, periodic]
    infer_instance
  let g (a : Field (periodic d)) (x : UnitAddTorus (Fin d)) :
      EuclideanSpace ℂ (Fin d) :=
    UnitAddTorus.mFourier (-k) x • complexify d (a x)
  have hL1 (a : Field (periodic d)) : Integrable (fun x => a x) μ :=
    memLp_one_iff_integrable.mp (a.memLp.mono_exponent (by norm_num))
  have hb (a : Field (periodic d)) (x : UnitAddTorus (Fin d)) :
      ‖g a x‖ ≤ ‖complexify d‖ * ‖a x‖ := by
    have hk := (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x
    rw [UnitAddTorus.mFourier_norm] at hk
    change ‖UnitAddTorus.mFourier (-k) x • complexify d (a x)‖ ≤ _
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans ((complexify d).le_opNorm _)
  have hi (a : Field (periodic d)) : Integrable (g a) μ := by
    apply ((hL1 a).norm.const_mul ‖complexify d‖).mono'
    · exact (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
        ((complexify d).continuous.comp_aestronglyMeasurable a.aestronglyMeasurable)
    · exact Eventually.of_forall (hb a)
  have hnorm (a : Field (periodic d)) : (∫ x, ‖a x‖ ∂μ) ≤ ‖a‖ := by
    rw [integral_norm_eq_lintegral_enorm a.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top a)
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) a.aestronglyMeasurable)
  have hbound (a : Field (periodic d)) : ‖torusFourier d a k‖ ≤ ‖complexify d‖ * ‖a‖ := by
    change ‖∫ x, g a x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ x, ‖g a x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖complexify d‖ * ‖a x‖ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((hL1 a).norm.const_mul ‖complexify d‖) (Eventually.of_forall (hb a))
      _ = ‖complexify d‖ * ∫ x, ‖a x‖ ∂μ := integral_const_mul _ _
      _ ≤ ‖complexify d‖ * ‖a‖ := mul_le_mul_of_nonneg_left (hnorm a) (norm_nonneg _)
  have hsub (a b : Field (periodic d)) :
      torusFourier d a k - torusFourier d b k = torusFourier d (a-b) k := by
    change (∫ x, g a x ∂μ) - (∫ x, g b x ∂μ) = ∫ x, g (a-b) x ∂μ
    rw [← integral_sub (hi a) (hi b)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b] with x hx
    simp [g, hx, map_sub, smul_sub]
  have hLip : LipschitzWith ‖complexify d‖₊
      (fun a : Field (periodic d) => torusFourier d a k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [dist_eq_norm, dist_eq_norm, hsub]
    exact hbound (a-b)
  exact hLip.continuous

/-- Countable sums of nonnegative Borel mode charges are Borel,
including at fields with divergent Sobolev series. -/
theorem torusSq_measurable (d m : ℕ)
    [MeasurableSpace (Field (periodic d))] [OpensMeasurableSpace (Field (periodic d))] :
    Measurable (torusSq d m) := by
  unfold torusSq
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, if_false]
    exact (continuous_const.mul ((torusFourier_continuous d k).norm.pow 2)).measurable.ennreal_ofReal

end Periodic

/-- Physical readouts needed by the Borel finite-front handoff, for each
dimension and both native domains. -/
theorem dimensional_charges_measurable (d : ℕ) (Ω : Domain)
    [MeasurableSpace (Field (model d Ω))]
    [OpensMeasurableSpace (Field (model d Ω))] :
    Measurable (charge d Ω) ∧ Measurable (midpoint d Ω) := by
  cases Ω
  · exact ⟨torusSq_measurable d (d-2), torusSq_measurable d (d-1)⟩
  · exact ⟨wholeSq_measurable d (d-2), wholeSq_measurable d (d-1)⟩

#check @weightedSq_lowerSemicontinuous
#check @wholeSq_measurable
#check @torusSq_measurable
#check @dimensional_charges_measurable

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
