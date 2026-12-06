import OddZetaConditional.Zeta7EulerMomentConstruction

/-!
# Exact Euler increments and sharper remainder bounds

The positive rational Euler recurrence and the actual positive moment model
give a strictly positive remainder, a one-half contraction under J -> J+1,
and the rational upper bound E_J <= 2 * (L_(J+1) - L_J).
No research input is declared or assumed in this module.
PREPARED_SOURCE: native work evidence must match the submitted revision.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AttackOnZeta.Zeta7EulerTailBounds

open Zeta7EulerHankel Zeta7PositiveEuler Zeta7EulerMomentConstruction

/-- The exact next rational Euler increment. -/
def eulerIncrement (J : ℕ) : ℚ :=
  eulerLower (J + 1) - eulerLower J

theorem harmonic_positive_length (d n : ℕ) :
    0 < Zeta7PositiveEuler.harmonic d (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      exact lt_of_lt_of_le ih (harmonic_le_succ d (n + 1))

/-- The next increment has a positive, exact harmonic readout. -/
theorem eulerIncrement_eq_harmonic (J : ℕ) :
    eulerIncrement J = (64 / 63 : ℚ) *
      (Zeta7PositiveEuler.harmonic 6 (J + 1) /
        (((J + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (J + 1))) := by
  unfold eulerIncrement eulerLower positiveEulerPartial
  rw [Finset.sum_range_succ]
  ring

theorem eulerIncrement_pos (J : ℕ) : 0 < eulerIncrement J := by
  rw [eulerIncrement_eq_harmonic]
  have h := harmonic_positive_length 6 J
  positivity

noncomputable section

open MeasureTheory Set

theorem eulerError_nonneg (J : ℕ) : 0 ≤ eulerError J := by
  have h := (zeta7_positiveEuler_bounds J).1
  rw [← eulerLower_cast J] at h
  dsimp [eulerError]
  linarith only [h]

/-- An exact telescoping identity, before estimating any error. -/
theorem eulerError_decomposition (J : ℕ) :
    eulerError J = (eulerIncrement J : ℝ) + eulerError (J + 1) := by
  simp only [eulerError, eulerIncrement, Rat.cast_sub]
  ring

/-- Strict positivity follows already from the next positive rational term. -/
theorem eulerError_pos (J : ℕ) : 0 < eulerError J := by
  have hinc : (0 : ℝ) < (eulerIncrement J : ℝ) := by
    exact_mod_cast eulerIncrement_pos J
  have hnext := eulerError_nonneg (J + 1)
  rw [eulerError_decomposition]
  exact add_pos_of_pos_of_nonneg hinc hnext

/-- The exact support 0 < y < 1/2 contracts each actual moment. -/
theorem eulerError_half_contraction (J : ℕ) :
    eulerError (J + 1) ≤ eulerError J / 2 := by
  have hpoint :
      (fun t => momentIntegrand (J + 1) t) ≤ᵐ[Zeta7EulerEnclosure.positiveMeasure]
        (fun t => momentIntegrand J t / 2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have hy := attenuation_bounds t ht
    have hpos := momentIntegrand_pos J t ht
    have he : momentIntegrand (J + 1) t =
        momentIntegrand J t * attenuation t := by
      simp only [momentIntegrand, pow_succ]
      ring
    rw [he]
    calc
      momentIntegrand J t * attenuation t ≤ momentIntegrand J t * (1 / 2) :=
        mul_le_mul_of_nonneg_left hy.2.le hpos.le
      _ = momentIntegrand J t / 2 := by ring
  have h := integral_mono_ae
    (momentIntegrand_integrable (J + 1))
    ((momentIntegrand_integrable J).div_const 2) hpoint
  rw [integral_div, ← eulerError_moment_readout (J + 1),
    ← eulerError_moment_readout J] at h
  exact h

/-- Every fixed finite shift contracts by the corresponding dyadic factor. -/
theorem eulerError_shift_contraction (J h : ℕ) :
    eulerError (J + h) ≤ eulerError J / (2 : ℝ) ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
      calc
        eulerError (J + (h + 1)) = eulerError ((J + h) + 1) := by
          congr 1 <;> omega
        _ ≤ eulerError (J + h) / 2 := eulerError_half_contraction (J + h)
        _ ≤ (eulerError J / (2 : ℝ) ^ h) / 2 :=
          div_le_div_of_nonneg_right ih (by norm_num)
        _ = eulerError J / (2 : ℝ) ^ (h + 1) := by
          rw [div_div, pow_succ]

/-- A finite rational increment bounds the unknown real remainder. -/
theorem eulerError_increment_bounds (J : ℕ) :
    (eulerIncrement J : ℝ) < eulerError J ∧
      eulerError J ≤ 2 * (eulerIncrement J : ℝ) := by
  have hdecomp := eulerError_decomposition J
  have hpos := eulerError_pos (J + 1)
  have hhalf := eulerError_half_contraction J
  constructor <;> linarith

/-- Adjacent Euler sums give a rational enclosure with adaptive width. -/
theorem ZETA7_ADJACENT_EULER_ENCLOSURE (J : ℕ) :
    (eulerLower (J + 1) : ℝ) < oddZeta 3 ∧
      oddZeta 3 ≤ 2 * (eulerLower (J + 1) : ℝ) - (eulerLower J : ℝ) := by
  have hpos := eulerError_pos (J + 1)
  have hupper := (eulerError_increment_bounds J).2
  simp only [eulerError, eulerIncrement, Rat.cast_sub] at hpos hupper
  constructor <;> linarith

end

end AttackOnZeta.Zeta7EulerTailBounds
