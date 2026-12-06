import OddZetaConditional.OddZetaEulerAnalytic
import OddZetaConditional.Zeta7EulerMomentConstruction

/-!
# Actual positive Euler--Hankel moments for every odd weight

The scalar moment identity is the actual all-odd Euler remainder from
OddZetaEulerAnalytic. Expanding a finite polynomial square identifies the
canonical Gram quadratic form with its integral. The polynomial coordinate
space and attenuation map are the same as in the seventh-zeta construction,
so its nonzero-polynomial support argument applies without a new hypothesis.

Strict positivity follows from continuity, positive density on t > 0, and
the positive measure of a nonempty open set. The bound attenuation < 1/2
then gives half-contraction of every Gram energy. These two proved facts
construct GramProviders for each intended odd weight k >= 1.

No conjecture, research axiom, arbitrary positive moment model, or omitted
proof is introduced. PREPARED_SOURCE: static source preparation only; no
local Lean/Lake execution or kernel audit. Matching native work-check evidence
is recorded separately for its exact source snapshot.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace AttackOnZeta.OddZetaEulerMomentConstruction

open OddZetaEulerStructure OddZetaEulerAnalytic

/-- The literal scalar moment density multiplied by a finite polynomial square. -/
def energyIntegrand (k J n : ℕ) (a : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  momentIntegrand k J t * (polynomialValue n a (attenuation t)) ^ 2

/-- Finite expansion supplies the shifted scalar moments of the Gram matrix. -/
theorem energyIntegrand_expansion
    (k J n : ℕ) (a : Fin (n + 1) → ℝ) (t : ℝ) :
    energyIntegrand k J n a t =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i * momentIntegrand k (J + i.val + j.val) t * a j := by
  simp only [energyIntegrand, OddZetaEulerStructure.polynomialValue,
    Zeta7EulerHankel.polynomialValue, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [OddZetaEulerAnalytic.momentIntegrand, pow_add]
  ring

theorem energyTerm_integrable
    (k J n : ℕ) (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    Integrable
      (fun t => a i * momentIntegrand k (J + i.val + j.val) t * a j)
      positiveMeasure :=
  ((momentIntegrand_integrable k _).const_mul (a i)).mul_const (a j)

theorem energyIntegrand_integrable
    (k J n : ℕ) (a : Fin (n + 1) → ℝ) :
    Integrable (energyIntegrand k J n a) positiveMeasure := by
  have he : energyIntegrand k J n a = fun t =>
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i * momentIntegrand k (J + i.val + j.val) t * a j :=
    funext (energyIntegrand_expansion k J n a)
  rw [he]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact energyTerm_integrable k J n a i j

/-- The actual canonical error matrix has exactly this integral quadratic form. -/
theorem gramEnergy_integral_readout
    (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) (a : Fin (n + 1) → ℝ) :
    gramEnergy k J n a =
      ∫ t, energyIntegrand k J n a t ∂positiveMeasure := by
  symm
  calc
    _ = ∫ t, (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i * momentIntegrand k (J + i.val + j.val) t * a j) ∂positiveMeasure :=
      integral_congr_ae
        (Filter.Eventually.of_forall (energyIntegrand_expansion k J n a))
    _ = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        a i * (∫ t, momentIntegrand k (J + i.val + j.val) t ∂positiveMeasure) * a j := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro j _
          rw [integral_mul_const, integral_const_mul]
        · intro j _
          exact energyTerm_integrable k J n a i j
      · intro i _
        apply integrable_finsetSum
        intro j _
        exact energyTerm_integrable k J n a i j
    _ = gramEnergy k J n a := by
      simp only [gramEnergy, errorGram, eulerError_moment_readout k hk]

/-- The coefficient polynomial and attenuation are weight-independent abbreviations. -/
theorem polynomialValue_nonzero_positive
    (n : ℕ) (a : Fin (n + 1) → ℝ) (ha : a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ polynomialValue n a (attenuation t) ≠ 0 :=
  Zeta7EulerMomentConstruction.polynomialValue_nonzero_positive n a ha

theorem energyIntegrand_continuous
    (k J n : ℕ) (a : Fin (n + 1) → ℝ) :
    Continuous (energyIntegrand k J n a) := by
  have hA : Continuous attenuation :=
    Zeta7EulerMomentConstruction.attenuation_continuous
  have hP : Continuous (fun t => polynomialValue n a (attenuation t)) := by
    simp only [OddZetaEulerStructure.polynomialValue, Zeta7EulerHankel.polynomialValue]
    fun_prop
  exact (momentIntegrand_continuous k J).mul (hP.pow 2)

/-- Every nonzero coefficient vector has strictly positive actual Gram energy. -/
theorem gramEnergy_pos
    (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) (a : Fin (n + 1) → ℝ) (ha : a ≠ 0) :
    0 < gramEnergy k J n a := by
  rw [gramEnergy_integral_readout k hk J n a]
  have hnonneg : 0 ≤ᵐ[positiveMeasure] energyIntegrand k J n a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (momentIntegrand_pos k hk J t ht).le (sq_nonneg _)
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg
    (energyIntegrand_integrable k J n a)).2
  have hc := energyIntegrand_continuous k J n a
  change 0 < (volume.restrict (Ioi (0 : ℝ)))
    (Function.support (energyIntegrand k J n a))
  rw [Measure.restrict_apply hc.isOpen_support.measurableSet]
  obtain ⟨t, ht, hpoly⟩ := polynomialValue_nonzero_positive n a ha
  apply (hc.isOpen_support.inter isOpen_Ioi).measure_pos volume
  refine ⟨t, ?_, ht⟩
  change energyIntegrand k J n a t ≠ 0
  exact mul_ne_zero (momentIntegrand_pos k hk J t ht).ne' (pow_ne_zero 2 hpoly)

/-- Support below one half contracts every actual Gram energy at the next shift. -/
theorem gramEnergy_half_contraction
    (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) (a : Fin (n + 1) → ℝ) :
    gramEnergy k (J + 1) n a ≤ gramEnergy k J n a / 2 := by
  have hpoint :
      (fun t => energyIntegrand k (J + 1) n a t)
        ≤ᵐ[positiveMeasure] (fun t => energyIntegrand k J n a t / 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hy := Zeta7EulerMomentConstruction.attenuation_bounds t ht
    have hnonneg : 0 ≤ energyIntegrand k J n a t :=
      mul_nonneg (momentIntegrand_pos k hk J t ht).le (sq_nonneg _)
    have he : energyIntegrand k (J + 1) n a t =
        energyIntegrand k J n a t * attenuation t := by
      simp only [energyIntegrand, OddZetaEulerAnalytic.momentIntegrand, pow_succ]
      ring
    rw [he]
    calc
      energyIntegrand k J n a t * attenuation t ≤
          energyIntegrand k J n a t * (1 / 2) :=
        mul_le_mul_of_nonneg_left hy.2.le hnonneg
      _ = energyIntegrand k J n a t / 2 := by ring
  have h := integral_mono_ae
    (energyIntegrand_integrable k (J + 1) n a)
    ((energyIntegrand_integrable k J n a).div_const 2) hpoint
  rw [integral_div, ← gramEnergy_integral_readout k hk (J + 1) n a,
    ← gramEnergy_integral_readout k hk J n a] at h
  exact h

/-- The actual all-odd moment construction supplies both finite Gram obligations. -/
theorem canonicalGramProviders (k : ℕ) (hk : 1 ≤ k) :
    OddZetaEulerStructure.GramProviders k where
  gram_pos := gramEnergy_pos k hk
  half_contraction := gramEnergy_half_contraction k hk

end AttackOnZeta.OddZetaEulerMomentConstruction
