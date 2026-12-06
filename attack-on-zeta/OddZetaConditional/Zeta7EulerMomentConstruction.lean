import OddZetaConditional.Zeta7EulerHankel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Constructing the actual Euler positive moment model

The exact geometric remainder from Zeta7EulerEnclosure supplies the scalar
moment identity. Finite expansion supplies the quadratic readout. A nonzero
coefficient polynomial cannot vanish on every attenuation value at n+1;
continuity and positivity of Lebesgue measure on open sets then give strict
Gram positivity. No research axiom is introduced.

PREPARED_SOURCE: native work-check evidence is recorded separately.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace AttackOnZeta.Zeta7EulerMomentConstruction

open Zeta7EulerHankel Zeta7EulerEnclosure

theorem attenuation_bounds (t : ℝ) (ht : 0 < t) :
    0 < attenuation t ∧ attenuation t < (1 / 2 : ℝ) := by
  have hx0 : 0 < decay t := Real.exp_pos _
  have hx1 : decay t < 1 := by
    unfold decay
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  unfold attenuation
  constructor <;> linarith

theorem attenuation_continuous : Continuous attenuation := by
  unfold attenuation decay
  fun_prop

theorem attenuation_injective : Function.Injective attenuation := by
  intro x y h
  have hd : decay x = decay y := by
    unfold attenuation at h
    linarith
  have he : -x = -y := Real.exp_injective hd
  linarith

theorem etaKernel_continuous : Continuous etaKernel := by
  unfold etaKernel
  apply Continuous.div
  · unfold weight moment
    fun_prop
  · unfold decay
    fun_prop
  · intro t
    have ht : 0 < decay t := Real.exp_pos _
    positivity

theorem etaKernel_nonneg (t : ℝ) : 0 ≤ etaKernel t := by
  have hx : 0 < decay t := Real.exp_pos _
  unfold etaKernel weight moment
  positivity

theorem etaKernel_pos (t : ℝ) (ht : 0 < t) : 0 < etaKernel t := by
  have hx : 0 < decay t := Real.exp_pos _
  unfold etaKernel weight moment
  positivity

theorem etaKernel_le_weight (t : ℝ) : etaKernel t ≤ weight t := by
  have hw : 0 ≤ weight t := by unfold weight moment; positivity
  have hx : 0 < decay t := Real.exp_pos _
  unfold etaKernel
  apply (div_le_iff₀ (by positivity : 0 < 1 + decay t)).2
  nlinarith [mul_nonneg hw hx.le]

/-- Integrability is obtained directly from the passed Gamma majorant. -/
theorem bareMoment_integrable (J : ℕ) :
    Integrable (fun t => etaKernel t * attenuation t ^ J) positiveMeasure := by
  have hc : Continuous (fun t => etaKernel t * attenuation t ^ J) :=
    etaKernel_continuous.mul (attenuation_continuous.pow J)
  apply weight_integrable.mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have hy := attenuation_bounds t ht
  have hp : attenuation t ^ J ≤ 1 := by
    simpa only [one_pow] using
      pow_le_pow_left₀ hy.1.le (show attenuation t ≤ 1 by linarith [hy.2]) J
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (etaKernel_nonneg t) (pow_nonneg hy.1.le J))]
  calc
    _ ≤ etaKernel t * 1 := mul_le_mul_of_nonneg_left hp (etaKernel_nonneg t)
    _ = etaKernel t := mul_one _
    _ ≤ weight t := etaKernel_le_weight t

theorem etaKernel_integrable : Integrable etaKernel positiveMeasure := by
  simpa only [pow_zero, mul_one] using bareMoment_integrable 0

theorem momentIntegrand_continuous (J : ℕ) : Continuous (momentIntegrand J) := by
  unfold momentIntegrand
  exact (continuous_const.mul etaKernel_continuous).mul
    (attenuation_continuous.pow J)

theorem momentIntegrand_pos (J : ℕ) (t : ℝ) (ht : 0 < t) :
    0 < momentIntegrand J t := by
  have hk := etaKernel_pos t ht
  have hy := (attenuation_bounds t ht).1
  unfold momentIntegrand
  positivity

theorem momentIntegrand_integrable (J : ℕ) :
    Integrable (momentIntegrand J) positiveMeasure := by
  change Integrable (fun t => (64 / 63 : ℝ) * etaKernel t * attenuation t ^ J)
    positiveMeasure
  simpa only [mul_assoc] using
    (bareMoment_integrable J).const_mul (64 / 63 : ℝ)

/-- Recover the finite partial kernel without using its private proof. -/
theorem partialKernel_integrable (J : ℕ) :
    Integrable (partialKernel J) positiveMeasure := by
  apply (etaKernel_integrable.sub (bareMoment_integrable J)).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have h := partialKernel_remainder J t ht
  change etaKernel t - partialKernel J t =
    etaKernel t * attenuation t ^ J at h
  change etaKernel t - etaKernel t * attenuation t ^ J = partialKernel J t
  linarith only [h]

theorem bareMoment_integral (J : ℕ) :
    (∫ t, etaKernel t * attenuation t ^ J ∂positiveMeasure) =
      (63 / 64 : ℝ) * oddZeta 3 - eulerPartial J := by
  calc
    _ = ∫ t, etaKernel t - partialKernel J t ∂positiveMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact (partialKernel_remainder J t ht).symm
    _ = _ := by
      rw [integral_sub etaKernel_integrable (partialKernel_integrable J),
        etaKernel_integral, partialKernel_integral]

/-- Exact positive moment identification for the actual zeta(7) error. -/
theorem eulerError_moment_readout (J : ℕ) :
    eulerError J = ∫ t, momentIntegrand J t ∂positiveMeasure := by
  have hI : (∫ t, momentIntegrand J t ∂positiveMeasure) =
      (64 / 63 : ℝ) * ((63 / 64 : ℝ) * oddZeta 3 - eulerPartial J) := by
    simp only [momentIntegrand, mul_assoc]
    rw [integral_const_mul, bareMoment_integral]
  rw [hI]
  unfold eulerError
  rw [eulerLower_cast, Zeta7PositiveEuler.positiveEulerPartial_readout]
  ring

/-- Expanding the polynomial square identifies every shifted scalar moment. -/
theorem energyIntegrand_expansion (J m : ℕ) (a : Fin (m + 1) → ℝ) (t : ℝ) :
    energyIntegrand J m a t =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a i * momentIntegrand (J + i.val + j.val) t * a j := by
  simp only [energyIntegrand, polynomialValue, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentIntegrand, pow_add]
  ring

theorem energyTerm_integrable (J m : ℕ) (a : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) :
    Integrable (fun t => a i * momentIntegrand (J + i.val + j.val) t * a j)
      positiveMeasure :=
  ((momentIntegrand_integrable _).const_mul (a i)).mul_const (a j)

theorem energyIntegrand_integrable (J m : ℕ) (a : Fin (m + 1) → ℝ) :
    Integrable (energyIntegrand J m a) positiveMeasure := by
  have he : energyIntegrand J m a = fun t =>
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a i * momentIntegrand (J + i.val + j.val) t * a j :=
    funext (energyIntegrand_expansion J m a)
  rw [he]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact energyTerm_integrable J m a i j

theorem gramEnergy_integral_readout (J m : ℕ) (a : Fin (m + 1) → ℝ) :
    gramEnergy J m a = ∫ t, energyIntegrand J m a t ∂positiveMeasure := by
  symm
  calc
    _ = ∫ t, (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a i * momentIntegrand (J + i.val + j.val) t * a j) ∂positiveMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall (energyIntegrand_expansion J m a))
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a i * (∫ t, momentIntegrand (J + i.val + j.val) t ∂positiveMeasure) * a j := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro j _
          rw [integral_mul_const, integral_const_mul]
        · intro j _
          exact energyTerm_integrable J m a i j
      · intro i _
        apply integrable_finsetSum
        intro j _
        exact energyTerm_integrable J m a i j
    _ = gramEnergy J m a := by
      simp only [gramEnergy, errorGram, eulerError_moment_readout]

def coefficientPolynomial (m : ℕ) (a : Fin (m + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (m + 1), Polynomial.C (a i) * Polynomial.X ^ i.val

theorem coefficientPolynomial_coeff (m : ℕ) (a : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    (coefficientPolynomial m a).coeff j.val = a j := by
  classical
  simp [coefficientPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff]

theorem coefficientPolynomial_eval (m : ℕ) (a : Fin (m + 1) → ℝ) (y : ℝ) :
    (coefficientPolynomial m a).eval y = polynomialValue m a y := by
  simp [coefficientPolynomial, polynomialValue, Polynomial.eval_finsetSum]

theorem coefficientPolynomial_ne_zero (m : ℕ) (a : Fin (m + 1) → ℝ)
    (ha : a ≠ 0) : coefficientPolynomial m a ≠ 0 := by
  intro hp
  apply ha
  funext i
  have hc := coefficientPolynomial_coeff m a i
  rw [hp, Polynomial.coeff_zero] at hc
  exact hc.symm

/-- A nonzero polynomial cannot vanish on the infinite injective attenuation
sequence y(n+1); no arbitrary measure or spectral support is assumed. -/
theorem polynomialValue_nonzero_positive (m : ℕ) (a : Fin (m + 1) → ℝ)
    (ha : a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ polynomialValue m a (attenuation t) ≠ 0 := by
  by_contra! h
  apply coefficientPolynomial_ne_zero m a ha
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => attenuation ((n : ℝ) + 1)) := by
    intro i j hij
    have hh := attenuation_injective hij
    have hc : (i : ℝ) = (j : ℝ) := by linarith
    exact_mod_cast hc
  have hinf : Set.Infinite (Set.range (fun n : ℕ => attenuation ((n : ℝ) + 1))) :=
    Set.infinite_range_of_injective hinj
  apply hinf.mono
  rintro y ⟨n, rfl⟩
  change (coefficientPolynomial m a).eval (attenuation ((n : ℝ) + 1)) = 0
  rw [coefficientPolynomial_eval]
  exact h ((n : ℝ) + 1) (by positivity)

theorem energyIntegrand_continuous (J m : ℕ) (a : Fin (m + 1) → ℝ) :
    Continuous (energyIntegrand J m a) := by
  have hM := momentIntegrand_continuous J
  have hA := attenuation_continuous
  unfold energyIntegrand polynomialValue
  fun_prop

/-- Strict Gram positivity follows from the actual full interval support. -/
theorem gramEnergy_pos (J m : ℕ) (a : Fin (m + 1) → ℝ) (ha : a ≠ 0) :
    0 < gramEnergy J m a := by
  rw [gramEnergy_integral_readout]
  have hnonneg : 0 ≤ᵐ[positiveMeasure] energyIntegrand J m a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (momentIntegrand_pos J t ht).le (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg
    (energyIntegrand_integrable J m a)).2
  have hc := energyIntegrand_continuous J m a
  change 0 < (volume.restrict (Ioi (0 : ℝ)))
    (Function.support (energyIntegrand J m a))
  rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
  obtain ⟨t, ht, hpoly⟩ := polynomialValue_nonzero_positive m a ha
  apply (hc.isOpen_support.inter isOpen_Ioi).measure_pos volume
  refine ⟨t, ?_, ht⟩
  change energyIntegrand J m a t ≠ 0
  exact mul_ne_zero (momentIntegrand_pos J t ht).ne' (pow_ne_zero 2 hpoly)

/-- AX01's complete identified model is constructed from the existing Euler
identity. The remaining determinant, trial and arithmetic inputs are separate. -/
theorem ZETA7_EULER_POSITIVE_MOMENT_IDENTIFICATION : EulerMomentModel where
  moment_integrable := momentIntegrand_integrable
  moment_readout := eulerError_moment_readout
  energy_integrable := energyIntegrand_integrable
  energy_readout := gramEnergy_integral_readout
  strict_energy := gramEnergy_pos

end AttackOnZeta.Zeta7EulerMomentConstruction

end
