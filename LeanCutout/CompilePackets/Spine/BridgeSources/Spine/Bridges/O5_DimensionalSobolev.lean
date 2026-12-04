import Spine.Bridges.O5_WeightedFourierHandoff
import Spine.Bridges.O5_EuclideanFourierSplit
import Spine.Bridges.O5_PeriodicFourierSplit
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # O5 native homogeneous Fourier Sobolev moment

Both actual native Fourier splits supply the common receiving relation.
The torus zero-frequency assumption is explicit; on Euclidean space
the single zero frequency has zero volume in positive dimension.

The resulting bound is a strong physical p-moment bound for the
original squared homogeneous Fourier charge, with a constant depending
only on dimension, moment order, and domain. No arbitrary Fourier
surrogate, prior Lp membership, or global PDE regularity is assumed.

The source and its dependencies are not native-verified.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

def wholeRadius (d : ℕ) (ξ : Vec d) : ℝ := 2*Real.pi*‖ξ‖

theorem wholeRadius_nonneg (d : ℕ) (ξ : Vec d) : 0 ≤ wholeRadius d ξ := by
  unfold wholeRadius
  positivity

theorem wholeRadius_measurable (d : ℕ) : Measurable (wholeRadius d) := by
  unfold wholeRadius
  fun_prop

theorem wholeFourierMoment_eq (d m : ℕ) (u : Field (euclidean d)) :
    FourierMoment volume (wholeRadius d) (fun ξ => ‖wholeFourier d u ξ‖) m =
      wholeSq d m u := by
  unfold FourierMoment wholeSq wholeRadius
  apply lintegral_congr
  intro ξ
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

theorem torusFourierMoment_eq (d m : ℕ) (u : Field (periodic d))
    (hmean : torusFourier d u 0 = 0) :
    FourierMoment Measure.count (latticeRadius d) (fun k => ‖torusFourier d u k‖) m =
      torusSq d m u := by
  classical
  unfold FourierMoment torusSq
  rw [lintegral_count]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [hmean]
  · rw [if_neg hk,← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
    rfl

/-- Convert the actual Euclidean complex vector split to the scalar
norm receiving relation. No measurable choice across radii is needed. -/
theorem wholePhysicalFourierSplit (d : ℕ) (hd : 0 < d) (u : Field (euclidean d)) :
    PhysicalFourierSplit (volume : Measure (Vec d)) (volume : Measure (Vec d))
      (fun x => ‖u x‖) (wholeRadius d) (fun ξ => ‖wholeFourier d u ξ‖) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  intro R hR
  obtain ⟨lo,hi,hsum,hlo,hhi⟩ := GGH_EUCLIDEAN_FOURIER_SPLIT d u R
  let S := wholeLowBall d R
  let b (ξ : Vec d) := ‖wholeFourier d u ξ‖
  have hSae : lowFrequency (wholeRadius d) R =ᵐ[(volume : Measure (Vec d))] S := by
    have hz : ∀ᵐ ξ ∂(volume : Measure (Vec d)),ξ ≠ (0:Vec d) := by
      rw [ae_iff]
      simp
    filter_upwards [hz] with ξ hξ
    have hpos : 0 < wholeRadius d ξ := by
      unfold wholeRadius
      exact mul_pos (by positivity) (norm_pos_iff.mpr hξ)
    change (0 < wholeRadius d ξ ∧ wholeRadius d ξ ≤ R) =
      (wholeRadius d ξ ≤ R)
    simp [hpos]
  letI : IsFiniteMeasure ((volume : Measure (Vec d)).restrict S) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using wholeLowBall_finiteVolume d R⟩
  have hb : IntegrableOn b S volume :=
    (memLp_one_iff_integrable.mp
      (((wholeFourier d u).memLp.restrict S).mono_exponent (by norm_num))).norm
  have hA : (lowAmplitude volume (wholeRadius d) b R).toReal = ∫ ξ in S,b ξ := by
    unfold lowAmplitude
    rw [setLIntegral_congr hSae,
      ← ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall fun _ => norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
  refine ⟨fun x => ‖hi x‖,?_,?_⟩
  · have H := Lp.coeFn_add lo hi
    rw [hsum] at H
    filter_upwards [H,(complexify d).coeFn_compLp u,hlo] with x hx hcx hl
    change (complexify d).compLp u x = lo x+hi x at hx
    rw [hcx] at hx
    rw [hA]
    calc
      ‖u x‖ = ‖complexify d (u x)‖ := (complexify_norm_eq d _).symm
      _ = ‖lo x+hi x‖ := congrArg norm hx
      _ ≤ ‖lo x‖+‖hi x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hl _
  · rw [lp2_sq_lintegral]
    exact hhi

private theorem finite_count_amplitude {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (s : Finset Z) (b : Z → ℝ)
    (hb : ∀ z,0 ≤ b z) :
    (∫⁻ z in (s:Set Z),ENNReal.ofReal (b z) ∂Measure.count).toReal =
      ∑ z ∈ s,b z := by
  classical
  rw [← lintegral_indicator s.measurableSet,lintegral_count]
  have H : (∑' z,(s:Set Z).indicator (fun z => ENNReal.ofReal (b z)) z) =
      ∑ z ∈ s,ENNReal.ofReal (b z) := by
    rw [tsum_eq_sum (s:=s)]
    · exact Finset.sum_congr rfl fun z hz => Set.indicator_of_mem hz _
    · intro z hz
      exact Set.indicator_of_notMem hz _
  rw [H,← ENNReal.ofReal_sum_of_nonneg (fun z _ => hb z),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun z _ => hb z)]

/-- Same receiving relation on the original periodic Haar space,
where the frequency measure is the actual lattice counting measure. -/
theorem torusPhysicalFourierSplit (d : ℕ) (u : Field (periodic d))
    (hmean : torusFourier d u 0 = 0) :
    PhysicalFourierSplit (periodic d).μ (Measure.count : Measure (TorusMode d))
      (fun x => ‖u x‖) (latticeRadius d) (fun k => ‖torusFourier d u k‖) := by
  intro R hR
  obtain ⟨lo,hi,hsum,hlo,hhi⟩ := GGH_PERIODIC_FOURIER_SPLIT d u hmean hR
  let s := (lattice_lowFrequency_finite d R hR).toFinset
  have he : (lowAmplitude Measure.count (latticeRadius d)
      (fun k => ‖torusFourier d u k‖) R).toReal =
        ∑ k ∈ s,‖torusFourier d u k‖ := by
    unfold lowAmplitude
    have hS : (s:Set (TorusMode d)) = lowFrequency (latticeRadius d) R :=
      Set.Finite.coe_toFinset _
    rw [← hS]
    exact finite_count_amplitude s _ (fun _ => norm_nonneg _)
  refine ⟨fun x => ‖hi x‖,?_,?_⟩
  · have H := Lp.coeFn_add lo hi
    rw [hsum] at H
    filter_upwards [H,(complexify d).coeFn_compLp u,hlo] with x hx hcx hl
    change (complexify d).compLp u x = lo x+hi x at hx
    rw [hcx] at hx
    rw [he]
    calc
      ‖u x‖ = ‖complexify d (u x)‖ := (complexify_norm_eq d _).symm
      _ = ‖lo x+hi x‖ := congrArg norm hx
      _ ≤ ‖lo x‖+‖hi x‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right hl _
  · rw [lp2_sq_lintegral]
    exact hhi

/-- m=2s is the integer weight exponent in the native MMSM norm. -/
def sobolevExponent (d m : ℕ) : ℝ := 2*(d:ℝ)/((d-m:ℕ):ℝ)

private theorem sobolevParameters (d m : ℕ) (hm0 : 0 < m) (hm : m < d) :
    0 < ((d-m:ℕ):ℝ)/2 ∧ 2 < sobolevExponent d m ∧
      (((d-m:ℕ):ℝ)/2)*(sobolevExponent d m-2) = (m:ℝ) := by
  have hdiff : 0 < ((d-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hcast : ((d-m:ℕ):ℝ) = (d:ℝ)-(m:ℝ) := Nat.cast_sub hm.le
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm0
  refine ⟨by positivity,?_,?_⟩
  · unfold sobolevExponent
    apply (lt_div_iff₀ hdiff).2
    rw [hcast]
    linarith
  · unfold sobolevExponent
    field_simp [hdiff.ne']
    rw [hcast]
    <;> ring

def sobolevMomentBound (L p : ℝ) (E : ℝ≥0∞) : ℝ≥0∞ :=
  ((4*ENNReal.ofReal p)*(ENNReal.ofReal ((2*L*Real.sqrt E.toReal)^(p-2))*E))/
    ENNReal.ofReal (p-2)

/-- Strong whole-space embedding in the exact squared spectral moment
normalization. In particular no restriction is imposed at low but
nonzero Euclidean frequencies. -/
theorem GGH_EUCLIDEAN_HOMOGENEOUS_SOBOLEV_MOMENT
    (d m : ℕ) (hm0 : 0 < m) (hm : m < d) :
    ∃ L : ℝ,0 < L ∧ ∀ u : Field (euclidean d),
      wholeSq d m u < ⊤ →
      (∫⁻ x,ENNReal.ofReal (‖u x‖^(sobolevExponent d m)) ∂(volume : Measure (Vec d))) ≤
        sobolevMomentBound L (sobolevExponent d m) (wholeSq d m u) := by
  have hd : 0 < d := hm0.trans hm
  let V := (volume : Measure (Vec d)) (Metric.closedBall 0 (1/(2*Real.pi)))
  have hV : V < ⊤ := isCompact_closedBall.measure_lt_top
  obtain ⟨L,hL,hW⟩ := inverseWeightVolume_uniform
    (volume : Measure (Vec d)) (wholeRadius d) (wholeRadius_measurable d)
    d m hm V hV (euclidean_lowFrequency_growth d hd)
  obtain ⟨hα,hp,hexp⟩ := sobolevParameters d m hm0 hm
  refine ⟨L,hL,fun u hu => ?_⟩
  have H := strongMoment_of_physicalFourierSplit
    (volume : Measure (Vec d)) (volume : Measure (Vec d))
    (fun x => ‖u x‖) (wholeRadius d) (fun ξ => ‖wholeFourier d u ξ‖)
    u.aestronglyMeasurable.norm.aemeasurable (Eventually.of_forall fun _ => norm_nonneg _)
    (wholeRadius_measurable d) (wholeRadius_nonneg d)
    (wholeFourier d u).aestronglyMeasurable.norm.aemeasurable (fun _ => norm_nonneg _)
    m hα hp hL hexp (by rwa [wholeFourierMoment_eq]) hW (wholePhysicalFourierSplit d hd u)
  simpa only [wholeFourierMoment_eq,sobolevMomentBound] using H

/-- Same strong embedding on the original periodic measure. The
zero-mode condition is explicit because a nonzero constant cannot
be controlled by the homogeneous seminorm. -/
theorem GGH_PERIODIC_HOMOGENEOUS_SOBOLEV_MOMENT
    (d m : ℕ) (hm0 : 0 < m) (hm : m < d) :
    ∃ L : ℝ,0 < L ∧ ∀ u : Field (periodic d),
      torusFourier d u 0 = 0 → torusSq d m u < ⊤ →
      (∫⁻ x,ENNReal.ofReal (‖u x‖^(sobolevExponent d m)) ∂(periodic d).μ) ≤
        sobolevMomentBound L (sobolevExponent d m) (torusSq d m u) := by
  obtain ⟨L,hL,hW⟩ := inverseWeightVolume_uniform
    (Measure.count : Measure (TorusMode d)) (latticeRadius d) (latticeRadius_measurable d)
    d m hm (ENNReal.ofReal ((3/(2*Real.pi))^d)) ENNReal.ofReal_lt_top
    (lattice_lowFrequency_growth d)
  obtain ⟨hα,hp,hexp⟩ := sobolevParameters d m hm0 hm
  refine ⟨L,hL,fun u hmean hu => ?_⟩
  have hb : Measurable (fun k : TorusMode d => ‖torusFourier d u k‖) :=
    Measurable.of_discrete
  have H := strongMoment_of_physicalFourierSplit
    (periodic d).μ (Measure.count : Measure (TorusMode d))
    (fun x => ‖u x‖) (latticeRadius d) (fun k => ‖torusFourier d u k‖)
    u.aestronglyMeasurable.norm.aemeasurable (Eventually.of_forall fun _ => norm_nonneg _)
    (latticeRadius_measurable d) (latticeRadius_nonneg d)
    hb.aemeasurable (fun _ => norm_nonneg _)
    m hα hp hL hexp (by rwa [torusFourierMoment_eq d m u hmean]) hW
    (torusPhysicalFourierSplit d u hmean)
  simpa only [torusFourierMoment_eq d m u hmean,sobolevMomentBound] using H

/-- The receiving strong moment is finite whenever the original
spectral charge is finite. No conversion of infinity to zero is used. -/
theorem sobolevMomentBound_lt_top (L p : ℝ) (hp : 2 < p)
    (E : ℝ≥0∞) (hE : E < ⊤) :
    sobolevMomentBound L p E < ⊤ := by
  unfold sobolevMomentBound
  apply ENNReal.div_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)).ne
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

#check @wholePhysicalFourierSplit
#check @torusPhysicalFourierSplit
#check @GGH_EUCLIDEAN_HOMOGENEOUS_SOBOLEV_MOMENT
#check @GGH_PERIODIC_HOMOGENEOUS_SOBOLEV_MOMENT

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
