import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# E09: strict positivity of polynomial-square integrals

A measure that assigns positive mass to every positive open interval gives
strictly positive integrals of `t^ε * p(t)^2` on `(0, ∞)` whenever `p` is a
nonzero real polynomial and the displayed function is integrable. The natural
exponent includes both the ordinary and shifted moment forms.

The proof uses the finite-root theorem to find a positive interval on which
`p` never vanishes. It then proves positive measure of the integrand's support;
strict positivity of the desired integral is not an input. Restricting to
`(0, ∞)` permits arbitrary additional mass elsewhere in the original measure.

This independent edge does not construct the measure associated with the
zeta-seven moments or prove their analytic integral representation. Prepared
source and static inspection are distinct from a native work pass or final
certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial MeasureTheory Set
open scoped MeasureTheory

namespace Zeta7Spine.PositivePolynomialIntegral

/-- Positive mass on every open interval with positive left endpoint. -/
def PositiveIntervalMass (μ : Measure ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → 0 < μ (Ioo a b)

/-- A nonzero real polynomial has no zeros on some positive open interval. -/
theorem exists_positive_interval_eval_ne_zero (p : ℝ[X]) (hp : p ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∈ Ioo a b, p.eval t ≠ 0 := by
  obtain ⟨r, hr⟩ := p.exists_max_root hp
  refine ⟨max r 0 + 1, max r 0 + 2, ?_, ?_, ?_⟩
  · have hmax : (0 : ℝ) ≤ max r 0 := le_max_right r 0
    linarith
  · linarith
  · intro t ht hzero
    have htr : t ≤ r := hr t hzero
    have hrmax : r ≤ max r 0 := le_max_left r 0
    have hat : max r 0 + 1 < t := ht.1
    linarith

/-- Restriction to the positive half-line preserves each positive interval's mass. -/
theorem restrict_positive_interval_mass (μ : Measure ℝ)
    (hμ : PositiveIntervalMass μ) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    0 < (μ.restrict (Ioi (0 : ℝ))) (Ioo a b) := by
  rw [Measure.restrict_eq_self μ (show Ioo a b ⊆ Ioi (0 : ℝ) from
    fun _ ht => lt_trans ha ht.1)]
  exact hμ a b ha hab

/-- Every natural power times a nonzero polynomial square has a strictly positive integral. -/
theorem integral_pow_mul_sq_pos (μ : Measure ℝ) (hμ : PositiveIntervalMass μ)
    (p : ℝ[X]) (hp : p ≠ 0) (ε : ℕ)
    (hint : Integrable (fun t : ℝ => t ^ ε * (p.eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ)))) :
    0 < ∫ t in Ioi (0 : ℝ), t ^ ε * (p.eval t) ^ (2 : ℕ) ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t ^ ε * (p.eval t) ^ (2 : ℕ)) := by
    exact ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht =>
      mul_nonneg (pow_nonneg (le_of_lt ht) ε) (sq_nonneg (p.eval t)))
  apply (integral_pos_iff_support_of_nonneg_ae hnonneg hint).2
  obtain ⟨a, b, ha, hab, hnonzero⟩ := exists_positive_interval_eval_ne_zero p hp
  have hsubset : Ioo a b ⊆
      Function.support (fun t : ℝ => t ^ ε * (p.eval t) ^ (2 : ℕ)) := by
    intro t ht
    change t ^ ε * (p.eval t) ^ (2 : ℕ) ≠ 0
    exact mul_ne_zero (pow_ne_zero ε (ne_of_gt (lt_trans ha ht.1)))
      (pow_ne_zero 2 (hnonzero t ht))
  exact lt_of_lt_of_le (restrict_positive_interval_mass μ hμ a b ha hab)
    (measure_mono hsubset)

/-- Strict positivity for the ordinary polynomial-square moment form. -/
theorem integral_sq_pos (μ : Measure ℝ) (hμ : PositiveIntervalMass μ)
    (p : ℝ[X]) (hp : p ≠ 0)
    (hint : Integrable (fun t : ℝ => (p.eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ)))) :
    0 < ∫ t in Ioi (0 : ℝ), (p.eval t) ^ (2 : ℕ) ∂μ := by
  have hint0 : Integrable (fun t : ℝ => t ^ (0 : ℕ) * (p.eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ))) := by
    simpa only [pow_zero, one_mul] using hint
  simpa only [pow_zero, one_mul] using integral_pow_mul_sq_pos μ hμ p hp 0 hint0

/-- Strict positivity for the shifted polynomial-square moment form. -/
theorem integral_mul_sq_pos (μ : Measure ℝ) (hμ : PositiveIntervalMass μ)
    (p : ℝ[X]) (hp : p ≠ 0)
    (hint : Integrable (fun t : ℝ => t * (p.eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ)))) :
    0 < ∫ t in Ioi (0 : ℝ), t * (p.eval t) ^ (2 : ℕ) ∂μ := by
  have hint1 : Integrable (fun t : ℝ => t ^ (1 : ℕ) * (p.eval t) ^ (2 : ℕ))
      (μ.restrict (Ioi (0 : ℝ))) := by
    simpa only [pow_one] using hint
  simpa only [pow_one] using integral_pow_mul_sq_pos μ hμ p hp 1 hint1

end Zeta7Spine.PositivePolynomialIntegral
