import LanglandsAssembly.GrandRHFourierClosure

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Topology

namespace LanglandsAssembly
namespace GrandRHNativeCircle

open GrandRHArithmeticSkeleton GrandRHAxiomTransport GrandRHFourierClosure

/-!
# Native normalized circle base and arithmetic square-energy criterion

Use the pinned Mathlib additive-circle Fourier theory, instead of assuming
existence of a normalized Fourier base. The density-series integral exchange
remains explicit; the actual base, its support, and its moments are constructed.
The weighted L² criterion is derived independently by scalar comparisons.
No new custom axiom or change to the completed Grand RH target.
-/

def WeightedL2 (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b →
    Summable (fun k : ℕ => ‖weightedCoefficient c b k‖ ^ 2)

def weightedEnergy (c : ℕ → ℂ) (b : ℝ) : ℝ :=
  ∑' k : ℕ, ‖weightedCoefficient c b k‖ ^ 2

theorem weightedEnergy_nonneg (c : ℕ → ℂ) (b : ℝ) :
    0 ≤ weightedEnergy c b :=
  tsum_nonneg (fun _ => sq_nonneg _)

theorem weightedL2_of_weightedL1 (c : ℕ → ℂ)
    (h : WeightedL1 c) : WeightedL2 c := by
  intro b hb
  have hs := h b hb
  have hdom : Summable (fun k : ℕ =>
      weightMass c b * ‖weightedCoefficient c b k‖) := hs.mul_left _
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hdom
  intro k
  have hk : ‖weightedCoefficient c b k‖ ≤ weightMass c b := by
    have hh := Summable.sum_le_tsum ({k} : Finset ℕ)
      (fun j _ => norm_nonneg (weightedCoefficient c b j)) hs
    simpa [weightMass] using hh
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

theorem subexponential_of_weightedL2 (c : ℕ → ℂ)
    (h : WeightedL2 c) : Subexponential c := by
  intro b hb
  have hb0 : 0 < b := by linarith
  refine ⟨1 + weightedEnergy c b, by linarith [weightedEnergy_nonneg c b], ?_⟩
  intro k
  have hs : ‖weightedCoefficient c b k‖ ^ 2 ≤ weightedEnergy c b := by
    have hh := Summable.sum_le_tsum ({k} : Finset ℕ)
      (fun j _ => sq_nonneg ‖weightedCoefficient c b j‖) (h b hb)
    simpa [weightedEnergy] using hh
  have hn : ‖weightedCoefficient c b k‖ ≤ 1 + weightedEnergy c b := by
    nlinarith only [hs, sq_nonneg (‖weightedCoefficient c b k‖ - (1 / 2 : ℝ))]
  rw [norm_weightedCoefficient c b hb0 k] at hn
  exact (div_le_iff₀ (pow_pos hb0 k)).mp hn

theorem weightedL2_iff_subexponential (c : ℕ → ℂ) :
    WeightedL2 c ↔ Subexponential c :=
  ⟨subexponential_of_weightedL2 c,
    fun h => weightedL2_of_weightedL1 c (weightedL1_of_subexponential c h)⟩

theorem weightedL2_iff_weightedL1 (c : ℕ → ℂ) :
    WeightedL2 c ↔ WeightedL1 c :=
  (weightedL2_iff_subexponential c).trans (weightedL1_iff_subexponential c).symm

theorem positiveToeplitz_iff_weightedL2 (c : ℕ → ℂ) :
    PositiveToeplitz c ↔ WeightedL2 c :=
  (positiveToeplitz_iff_weightedL1 c).trans (weightedL2_iff_weightedL1 c).symm

def AutomorphicWeightedL2 (A : AutomorphicData) : Prop :=
  ∀ D : A.Datum, WeightedL2 (finitePrimeLaguerre A D)

theorem automorphicWeightedL2_iff_weightedL1 (A : AutomorphicData) :
    AutomorphicWeightedL2 A ↔ AutomorphicWeightedL1 A := by
  constructor
  · intro h D
    exact (weightedL2_iff_weightedL1 _).mp (h D)
  · intro h D
    exact (weightedL2_iff_weightedL1 _).mpr (h D)

theorem GRAND_RH_COMPLETED_FROM_WEIGHTED_L2
    (A : AutomorphicData) (C : CompletedData A) (U : CompletedAutomorphicUniverse)
    (E : ExactCompletedCoverage C U) (tail : ExponentialTail A)
    (obs : TaylorObstruction A) (h : AutomorphicWeightedL2 A) :
    GRAND_RH_COMPLETED_ON U :=
  GRAND_RH_COMPLETED_FROM_WEIGHTED_L1 A C U E tail obs
    ((automorphicWeightedL2_iff_weightedL1 A).mp h)

theorem completedRH_iff_automorphicWeightedL2
    (A : AutomorphicData) (C : CompletedData A)
    (tail : ExponentialTail A) (obs : TaylorObstruction A)
    (control : NoRightZeroTaylorControl A) (exactRight : CompletedRightExactness A C) :
    GRAND_RH_COMPLETED C ↔ AutomorphicWeightedL2 A :=
  (completedRH_iff_automorphicWeightedL1 A C tail obs control exactRight).trans
    (automorphicWeightedL2_iff_weightedL1 A).symm

/-! Native circle realization. Use period 1, so that the coordinate is
the genuine Fourier character exp(2 pi i x). -/

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev unitHaar : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

def circleCoord (x : AddCircle (1 : ℝ)) : ℂ :=
  fourier (T := (1 : ℝ)) 1 x

theorem circleCoord_continuous : Continuous circleCoord :=
  (fourier (T := (1 : ℝ)) 1).continuous

theorem circleCoord_norm (x : AddCircle (1 : ℝ)) :
    ‖circleCoord x‖ = 1 := by
  unfold circleCoord
  rw [fourier_one]
  exact Circle.norm_coe _

theorem circleCoord_pow (x : AddCircle (1 : ℝ)) (k : ℕ) :
    circleCoord x ^ k = fourier (T := (1 : ℝ)) (k : ℤ) x := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, fourier_zero]
  | succ k ih =>
    calc
      circleCoord x ^ (k + 1) =
          fourier (T := (1 : ℝ)) (k : ℤ) x *
            fourier (T := (1 : ℝ)) 1 x := by
              rw [pow_succ, ih] <;> rfl
      _ = fourier (T := (1 : ℝ)) ((k : ℤ) + 1) x := fourier_add.symm
      _ = fourier (T := (1 : ℝ)) ((k + 1 : ℕ) : ℤ) x := by
        congr 1 <;> omega

theorem circleCoord_mixed (x : AddCircle (1 : ℝ)) (j k : ℕ) :
    (star (circleCoord x)) ^ j * circleCoord x ^ k =
      fourier (T := (1 : ℝ)) ((k : ℤ) - (j : ℤ)) x := by
  calc
    _ = star (circleCoord x ^ j) * circleCoord x ^ k := by rw [star_pow]
    _ = star (fourier (T := (1 : ℝ)) (j : ℤ) x) *
          fourier (T := (1 : ℝ)) (k : ℤ) x := by
      rw [circleCoord_pow, circleCoord_pow]
    _ = fourier (T := (1 : ℝ)) (-(j : ℤ)) x *
          fourier (T := (1 : ℝ)) (k : ℤ) x := by
      rw [Complex.star_def, ← fourier_neg]
    _ = fourier (T := (1 : ℝ)) (-(j : ℤ) + (k : ℤ)) x := fourier_add.symm
    _ = _ := by
      have hidx : -(j : ℤ) + (k : ℤ) = (k : ℤ) - (j : ℤ) := by ring
      rw [hidx]

theorem haarIntegral_fourier (n : ℤ) :
    (∫ x : AddCircle (1 : ℝ), fourier (T := (1 : ℝ)) n x ∂unitHaar) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [fourier_zero]
  · rw [if_neg hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := unitHaar)
      (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1))

/-- Push forward normalized Haar measure along the actual Fourier character. -/
def normalizedCircleMeasure : Measure ℂ :=
  unitHaar.map circleCoord

theorem normalizedCircleMeasure_probability :
    IsProbabilityMeasure normalizedCircleMeasure := by
  unfold normalizedCircleMeasure
  exact Measure.isProbabilityMeasure_map circleCoord_continuous.measurable.aemeasurable

theorem normalizedCircleMeasure_onCircle :
    ∀ᵐ z ∂normalizedCircleMeasure, ‖z‖ = 1 := by
  unfold normalizedCircleMeasure
  have hset : MeasurableSet {z : ℂ | ‖z‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  exact (ae_map_iff circleCoord_continuous.measurable.aemeasurable hset).2
    (Filter.Eventually.of_forall circleCoord_norm)

theorem normalizedCircleMeasure_powerIntegrable (k : ℕ) :
    Integrable (fun z : ℂ => z ^ k) normalizedCircleMeasure := by
  letI : IsProbabilityMeasure normalizedCircleMeasure := normalizedCircleMeasure_probability
  have hc : Continuous (fun z : ℂ => z ^ k) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [normalizedCircleMeasure_onCircle] with z hz
  simp [norm_pow, hz]

theorem normalizedCircleMeasure_mixedIntegrable (j k : ℕ) :
    Integrable (fun z : ℂ => (star z) ^ j * z ^ k) normalizedCircleMeasure := by
  letI : IsProbabilityMeasure normalizedCircleMeasure := normalizedCircleMeasure_probability
  have hc : Continuous (fun z : ℂ => (star z) ^ j * z ^ k) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [normalizedCircleMeasure_onCircle] with z hz
  simp [norm_mul, norm_pow, hz]

theorem normalizedCircleMeasure_positivePowerZero (k : ℕ) (hk : 0 < k) :
    (∫ z : ℂ, z ^ k ∂normalizedCircleMeasure) = 0 := by
  have hc : Continuous (fun z : ℂ => z ^ k) := by fun_prop
  unfold normalizedCircleMeasure
  rw [integral_map_of_stronglyMeasurable circleCoord_continuous.measurable hc.stronglyMeasurable]
  simp_rw [circleCoord_pow]
  have hn : (k : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [haarIntegral_fourier, if_neg hn]

theorem normalizedCircleMeasure_mixedOrthogonal (j k : ℕ) :
    (∫ z : ℂ, (star z) ^ j * z ^ k ∂normalizedCircleMeasure) =
      if j = k then 1 else 0 := by
  have hc : Continuous (fun z : ℂ => (star z) ^ j * z ^ k) := by fun_prop
  unfold normalizedCircleMeasure
  rw [integral_map_of_stronglyMeasurable circleCoord_continuous.measurable hc.stronglyMeasurable]
  simp_rw [circleCoord_mixed]
  rw [haarIntegral_fourier]
  by_cases h : j = k
  · subst k
    simp
  · have hn : (k : ℤ) - (j : ℤ) ≠ 0 := by omega
    rw [if_neg hn, if_neg h]

/-- Concrete provider for the previously external normalized circle base. -/
def nativeCircleFourierBase : CircleFourierBase where
  measure := normalizedCircleMeasure
  probability := normalizedCircleMeasure_probability
  onCircle := normalizedCircleMeasure_onCircle
  powerIntegrable := normalizedCircleMeasure_powerIntegrable
  mixedIntegrable := normalizedCircleMeasure_mixedIntegrable
  positivePowerZero := normalizedCircleMeasure_positivePowerZero
  mixedOrthogonal := normalizedCircleMeasure_mixedOrthogonal

/-- Only the Fourier density series exchange remains as a standard analytic
provider in the circle-moment construction. The base is no longer external. -/
theorem circleMoments_iff_weightedL2_nativeBase (c : ℕ → ℂ)
    (E : ∀ b : ℝ, 1 < b → DensityFourierExchange c b nativeCircleFourierBase) :
    CircleMoments c ↔ WeightedL2 c :=
  (circleMoments_iff_weightedL1 c nativeCircleFourierBase E).trans
    (weightedL2_iff_weightedL1 c).symm

end GrandRHNativeCircle
end LanglandsAssembly
