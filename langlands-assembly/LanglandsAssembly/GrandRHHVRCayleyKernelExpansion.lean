import LanglandsAssembly.GrandRHHVRCayleyPolynomialReadout
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace LanglandsAssembly.GrandRHHVRCayleyPolynomialReadout

/-!
# Exact disk expansion of the squared-coordinate HVR kernel

The squared geometric rows are not guessed Taylor coefficients. Their
generating function is derived from the exact recurrence S_(k+1)=1+z*S_k
and z*conj(z)=1. Absolute convergence and the HVR probability measure
justify termwise integration. The formula includes z=1.

No new axiom. Matching the actual automorphic completion germ to this
integrated kernel is still a separate analytic identity.
-/

theorem cayleyGeometric_succ (z : ℂ) (k : ℕ) :
    cayleyGeometric z (k + 1) = 1 + z * cayleyGeometric z k := by
  unfold cayleyGeometric
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ']

@[simp] theorem cayleyGeometric_zero (z : ℂ) : cayleyGeometric z 0 = 1 := by
  simp [cayleyGeometric]

theorem cayleyGeometric_conj (z : ℂ) (k : ℕ) :
    cayleyGeometric (conj z) k = conj (cayleyGeometric z k) := by
  simp [cayleyGeometric, map_sum, map_pow]

private theorem unit_mul_conj (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

def geometricSquare (z : ℂ) (k : ℕ) : ℂ :=
  cayleyGeometric z k * cayleyGeometric (conj z) k

theorem geometricSquare_eq_norm (z : ℂ) (k : ℕ) :
    geometricSquare z k = (‖cayleyGeometric z k‖ ^ 2 : ℝ) := by
  rw [geometricSquare, cayleyGeometric_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Difference equation for the squared geometric row. -/
theorem geometricSquare_succ (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    geometricSquare z (k + 1) =
      1 + z * cayleyGeometric z k +
      conj z * cayleyGeometric (conj z) k + geometricSquare z k := by
  unfold geometricSquare
  rw [cayleyGeometric_succ, cayleyGeometric_succ]
  calc
    _ = 1 + z * cayleyGeometric z k +
        conj z * cayleyGeometric (conj z) k +
        (z * conj z) * (cayleyGeometric z k * cayleyGeometric (conj z) k) := by ring
    _ = _ := by rw [unit_mul_conj z hz, one_mul]

@[simp] theorem geometricSquare_zero (z : ℂ) : geometricSquare z 0 = 1 := by
  simp [geometricSquare]

private theorem quadraticGeometricSummable (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 hn
  have h0 := summable_geometric_of_norm_lt_one hn
  apply ((h2.add h0).mul_left (2 : ℝ)).of_norm_bounded
  intro k
  have hp : 0 ≤ r ^ k := pow_nonneg hr0 _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  have hq : ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  calc
    _ ≤ (2 * ((k : ℝ) ^ 2 + 1)) * r ^ k :=
      mul_le_mul_of_nonneg_right hq hp
    _ = _ := by ring

private theorem weightedSummable (a : ℕ → ℂ) (w : ℂ) (hw : ‖w‖ < 1)
    (h : ∀ k, ‖a k‖ ≤ ((k : ℝ) + 1) ^ 2) :
    Summable (fun k => a k * w ^ k) := by
  apply (quadraticGeometricSummable ‖w‖ (norm_nonneg w) hw).of_norm_bounded
  intro k
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h k) (pow_nonneg (norm_nonneg w) _)

private theorem rowSummable (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    Summable (fun k => cayleyGeometric z k * w ^ k) := by
  apply weightedSummable _ _ hw
  intro k
  have h := CAYLEY_GEOMETRIC_SQUARE_BOUND z hz k
  have hn : ‖cayleyGeometric z k‖ ≤ (k : ℝ) + 1 := by
    nlinarith [norm_nonneg (cayleyGeometric z k), Nat.cast_nonneg (R := ℝ) k]
  exact hn.trans (by nlinarith [Nat.cast_nonneg (R := ℝ) k])

private theorem squareSummable (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    Summable (fun k => geometricSquare z k * w ^ k) := by
  apply weightedSummable _ _ hw
  intro k
  rw [geometricSquare_eq_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact CAYLEY_GEOMETRIC_SQUARE_BOUND z hz k

private theorem weighted_tsum_shift (a : ℕ → ℂ) (w : ℂ)
    (h : Summable (fun k => a k * w ^ k)) :
    (∑' k, a k * w ^ k) = a 0 + w * ∑' k, a (k + 1) * w ^ k := by
  rw [h.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro k
  rw [pow_succ]
  ring

private theorem one_sub_ne_zero_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) :
    1 - w ≠ 0 := by
  intro h
  have hw1 : w = 1 := (sub_eq_zero.mp h).symm
  simpa [hw1] using hw

/-- The generating series of the ordinary geometric rows. -/
theorem CAYLEY_GEOMETRIC_HAS_SUM (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    HasSum (fun k => cayleyGeometric z k * w ^ k)
      (1 / ((1 - w) * (1 - z * w))) := by
  have hs := rowSummable z w hz hw
  have hg := hasSum_geometric_of_norm_lt_one hw
  have hn := one_sub_ne_zero_of_norm_lt_one w hw
  have hnz := one_sub_ne_zero_of_norm_lt_one (z * w) (by simpa [norm_mul, hz] using hw)
  let G := ∑' k, cayleyGeometric z k * w ^ k
  have htail : (∑' k, cayleyGeometric z (k + 1) * w ^ k) =
      (1 - w)⁻¹ + z * G := by
    calc
      _ = ∑' k, w ^ k + z * (cayleyGeometric z k * w ^ k) := by
        apply tsum_congr
        intro k
        rw [cayleyGeometric_succ]
        ring
      _ = _ := by
        rw [hg.summable.tsum_add (hs.mul_left z), hg.tsum_eq, tsum_mul_left]
  have hrec : G = 1 + w * ((1 - w)⁻¹ + z * G) := by
    have hh := weighted_tsum_shift (cayleyGeometric z) w hs
    rw [cayleyGeometric_zero, htail] at hh
    exact hh
  have hlin : G - w * z * G = 1 + w * (1 - w)⁻¹ := by
    linear_combination hrec
  have heq : G = 1 / ((1 - w) * (1 - z * w)) := by
    apply (eq_div_iff (mul_ne_zero hn hnz)).mpr
    calc
      _ = (G - w * z * G) * (1 - w) := by ring
      _ = _ := by rw [hlin]; field_simp [hn] <;> ring
  exact heq ▸ hs.hasSum

/-- Exact rational generating function for the squared rows, including z=1. -/
theorem CAYLEY_GEOMETRIC_SQUARE_HAS_SUM
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ < 1) :
    HasSum (fun k => geometricSquare z k * w ^ k)
      ((1 + w) / ((1 - w) * (1 - z * w) * (1 - conj z * w))) := by
  have hv : ‖conj z‖ = 1 := by rw [Complex.norm_conj, hz]
  have ha := squareSummable z w hz hw
  have hg := hasSum_geometric_of_norm_lt_one hw
  have hs := CAYLEY_GEOMETRIC_HAS_SUM z w hz hw
  have ht := CAYLEY_GEOMETRIC_HAS_SUM (conj z) w hv hw
  have hn := one_sub_ne_zero_of_norm_lt_one w hw
  have hnz := one_sub_ne_zero_of_norm_lt_one (z * w) (by simpa [norm_mul, hz] using hw)
  have hnv := one_sub_ne_zero_of_norm_lt_one (conj z * w) (by simpa [norm_mul, hv] using hw)
  let B := ∑' k, geometricSquare z k * w ^ k
  have htail : (∑' k, geometricSquare z (k + 1) * w ^ k) =
      (1 - w)⁻¹ + z * (1 / ((1 - w) * (1 - z * w))) +
        conj z * (1 / ((1 - w) * (1 - conj z * w))) + B := by
    calc
      _ = ∑' k, w ^ k + z * (cayleyGeometric z k * w ^ k) +
          conj z * (cayleyGeometric (conj z) k * w ^ k) +
          geometricSquare z k * w ^ k := by
        apply tsum_congr
        intro k
        rw [geometricSquare_succ z hz]
        ring
      _ = _ := by
        have h1 := hg.summable
        have h2 := hs.summable.mul_left z
        have h3 := ht.summable.mul_left (conj z)
        rw [((h1.add h2).add h3).tsum_add ha, (h1.add h2).tsum_add h3,
          h1.tsum_add h2, hg.tsum_eq, tsum_mul_left, tsum_mul_left,
          hs.tsum_eq, ht.tsum_eq]
  have hrec : B = 1 + w *
      ((1 - w)⁻¹ + z * (1 / ((1 - w) * (1 - z * w))) +
        conj z * (1 / ((1 - w) * (1 - conj z * w))) + B) := by
    have hh := weighted_tsum_shift (geometricSquare z) w ha
    rw [geometricSquare_zero, htail] at hh
    exact hh
  have hlin : (1 - w) * B = 1 + w *
      ((1 - w)⁻¹ + z * (1 / ((1 - w) * (1 - z * w))) +
        conj z * (1 / ((1 - w) * (1 - conj z * w)))) := by
    linear_combination hrec
  have hp := unit_mul_conj z hz
  have hpoly : (1 - z * w) * (1 - conj z * w) +
        w * z * (1 - conj z * w) + w * conj z * (1 - z * w) =
        (1 - w) * (1 + w) := by
    linear_combination -(w ^ 2) * hp
  have heq : B = (1 + w) / ((1 - w) * (1 - z * w) * (1 - conj z * w)) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hn hnz) hnv)).mpr
    calc
      _ = ((1 - w) * B) * ((1 - z * w) * (1 - conj z * w)) := by ring
      _ = ((1 - z * w) * (1 - conj z * w) +
          w * z * (1 - conj z * w) + w * conj z * (1 - z * w)) / (1 - w) := by
        rw [hlin]
        field_simp [hn, hnz, hnv] <;> ring
      _ = _ := by rw [hpoly]; field_simp [hn] <;> ring
  exact heq ▸ ha.hasSum

def shiftedRationalKernel (H : HVRPositiveResolvent) (q : ℝ) (w : ℂ) : ℂ :=
  ((1 + w) /
    ((1 - w) * (1 - cayleyPhase H q * w) *
      (1 - conj (cayleyPhase H q) * w))) /
    (1 + (shiftScale H q : ℂ))

/-- The exact integrand coefficients, not merely a norm envelope. -/
theorem CAYLEY_DENSITY_HAS_SUM (H : HVRPositiveResolvent)
    (q : ℝ) (hq : 0 ≤ q) (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun k => (cayleyDensity H k q : ℂ) * w ^ k)
      (shiftedRationalKernel H q w) := by
  have h := (CAYLEY_GEOMETRIC_SQUARE_HAS_SUM
    (cayleyPhase H q) w (cayleyPhase_norm_one H hq) hw).mul_left
      (1 + (shiftScale H q : ℂ))⁻¹
  have heq : (fun k => (1 + (shiftScale H q : ℂ))⁻¹ *
        (geometricSquare (cayleyPhase H q) k * w ^ k)) =
      (fun k => (cayleyDensity H k q : ℂ) * w ^ k) := by
    funext k
    rw [geometricSquare_eq_norm]
    unfold cayleyDensity
    push_cast
    ring
  rw [heq] at h
  convert h using 1
  unfold shiftedRationalKernel
  ring

/-- Integral of the actual rational kernel, with the historical scale. -/
def hvrCayleyGeneratingFunction (H : HVRPositiveResolvent) (w : ℂ) : ℂ :=
  (25 : ℂ) * (H.actualKappa : ℂ) *
    ∫ q : ℝ, shiftedRationalKernel H q w ∂H.sigma

private theorem cayleyDensity_measurable (H : HVRPositiveResolvent) (k : ℕ) :
    Measurable (cayleyDensity H k) := by
  unfold cayleyDensity cayleyGeometric cayleyPhase shiftedParameter shiftScale
  fun_prop

/-- Termwise integration is justified by the uniform polynomial envelope
and geometric decay. This discharges the measure/series interchange
in the actual HVR coefficient formula. -/
theorem HVR_CAYLEY_GENERATING_FUNCTION_HAS_SUM (H : HVRPositiveResolvent)
    (w : ℂ) (hw : ‖w‖ < 1) :
    HasSum (fun k => (hvrCayleyCoefficient H k : ℂ) * w ^ k)
      (hvrCayleyGeneratingFunction H w) := by
  letI : IsProbabilityMeasure H.sigma := H.probability
  have hs : Set.Icc (0 : ℝ) 1 ∈ ae H.sigma :=
    (mem_ae_iff_prob_eq_one (μ := H.sigma) measurableSet_Icc).2
      H.support_on_unit_interval
  have hae : ∀ᵐ q ∂H.sigma, q ∈ Set.Icc (0 : ℝ) 1 := hs
  let f : ℕ → ℝ → ℂ := fun k q => (cayleyDensity H k q : ℂ) * w ^ k
  let B : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ 2 * ‖w‖ ^ k
  have hbound : ∀ k, ∀ᵐ q ∂H.sigma, ‖f k q‖ ≤ B k := by
    intro k
    filter_upwards [hae] with q hq
    obtain ⟨hl, hu⟩ := cayleyDensity_bounds H k hq.1
    dsimp [f, B]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl]
    exact mul_le_mul_of_nonneg_right hu (pow_nonneg (norm_nonneg w) _)
  have hi : ∀ k, Integrable (f k) H.sigma := by
    intro k
    have hm : Measurable (f k) := by
      exact (Complex.continuous_ofReal.measurable.comp
        (cayleyDensity_measurable H k)).mul measurable_const
    exact (integrable_const (B k)).mono' hm.aestronglyMeasurable (hbound k)
  have hb : Summable B := quadraticGeometricSummable ‖w‖ (norm_nonneg w) hw
  have hab : Summable (fun k => ∫ q : ℝ, ‖f k q‖ ∂H.sigma) := by
    apply hb.of_norm_bounded
    intro k
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have hh := integral_mono_ae (hi k).norm (integrable_const (B k)) (hbound k)
    simpa [integral_const, Measure.real, measure_univ] using hh
  have hsum := hasSum_integral_of_summable_integral_norm hi hab
  have he : (∫ q : ℝ, ∑' k, f k q ∂H.sigma) =
      ∫ q : ℝ, shiftedRationalKernel H q w ∂H.sigma := by
    apply integral_congr_ae
    filter_upwards [hae] with q hq
    exact (CAYLEY_DENSITY_HAS_SUM H q hq.1 w hw).tsum_eq
  rw [he] at hsum
  have hscaled := hsum.mul_left ((25 : ℂ) * (H.actualKappa : ℂ))
  have hterm : (fun k => ((25 : ℂ) * (H.actualKappa : ℂ)) *
        ∫ q : ℝ, f k q ∂H.sigma) =
      (fun k => (hvrCayleyCoefficient H k : ℂ) * w ^ k) := by
    funext k
    dsimp [f, hvrCayleyCoefficient]
    rw [integral_mul_const, integral_complex_ofReal]
    push_cast
    ring
  rw [hterm] at hscaled
  exact hscaled

#print axioms CAYLEY_GEOMETRIC_SQUARE_HAS_SUM
#print axioms HVR_CAYLEY_GENERATING_FUNCTION_HAS_SUM

end LanglandsAssembly.GrandRHHVRCayleyPolynomialReadout
