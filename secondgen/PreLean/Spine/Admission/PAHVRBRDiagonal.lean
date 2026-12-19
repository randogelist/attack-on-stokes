import PreLean.Spine.Admission.PAHVRBRCentered
import PreLean.Spine.Admission.PAHVRBRDiagonalJet
import PreLean.Spine.Admission.PAHVRBRDiagonalRow

/-!
# Recovery of a polynomial value from two finite AHVRPNT readings

Allow the new odd value index to grow at least as fast as the stage.
The centered multiplier suppresses the response of the old gradient.
The term at 2 in the new partial then recovers the polynomial value.
-/

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

theorem brRead_eval_limit (p : Poly) :
    Tendsto (fun N => aeval (ahvrExplicitInput N) p) atTop (𝓝 (evalP p)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (ahvr_approx_eval ahvrExplicitInput_accuracy p)
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)

private theorem brRead_old_gradient (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => aeval (ahvrExplicitInput N) (brCentered (k N)) * brRead p N)
      atTop (𝓝 0) := by
  have ht := ((brDiagonalJet_limit k hk).mul
    (ahvrFiniteBinomial_div_two_pow ahvrExplicitInput_accuracy p.vars p)).const_mul (8 : ℂ)
  rw [zero_mul, mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [brCentered_eval, brRead]
  field_simp

theorem brRead_value_error (p : Poly) (a : ℂ) (ha : ‖a‖ ≤ 2) :
    Tendsto (fun N => (aeval (ahvrExplicitInput N) p - evalP p) * a ^ N)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (ahvr_approx_eval ahvrExplicitInput_accuracy p)
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ha N)
    (norm_nonneg _)

/-- The absolute error tends to zero for every fixed polynomial, including
singular relations, for any moving index k(N) eventually at least N. -/
theorem brRead_diagonal_error (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => brRead (brCentered (k N) * p) N -
      (Real.log 2 : ℂ) * evalP p * (5 / 4 : ℂ) ^ N) atTop (𝓝 0) := by
  have hrow := ((brRead_eval_limit p).mul (brDiagonalRow_limit k hk)).const_mul (8 : ℂ)
  have ht := ((brRead_old_gradient p k hk).add hrow).add
    ((brRead_value_error p (5 / 4) (by norm_num [norm_div, Complex.norm_ofNat])).const_mul
      (Real.log 2 : ℂ))
  simp only [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have hmul : brRead (brCentered (k N) * p) N =
      aeval (ahvrExplicitInput N) (brCentered (k N)) * brRead p N +
      aeval (ahvrExplicitInput N) p * brRead (brCentered (k N)) N :=
    ahvrFiniteBinomial_mul_vars _ _ _ _
  rw [hmul, brRead_centered]
  unfold brRead
  ring

/-- After normalization, the two finite readings recover log(2) times the
polynomial value. No rational-rank input is needed. -/
theorem brRead_diagonal_limit (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => brRead (brCentered (k N) * p) N / (5 / 4 : ℂ) ^ N)
      atTop (𝓝 ((Real.log 2 : ℂ) * evalP p)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (brRead_diagonal_error p k hk).norm.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4))
  refine ht.congr' ?_
  filter_upwards with N
  have hn : ‖(5 / 4 : ℂ) ^ N‖ = (5 / 4 : ℝ) ^ N := by
    rw [norm_pow, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
  rw [← hn, ← norm_div, sub_div,
    mul_div_cancel_right₀ _ (pow_ne_zero N (by norm_num : (5 / 4 : ℂ) ≠ 0))]

theorem brRead_diagonal_norm_limit (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => ‖brRead (brCentered (k N) * p) N‖ / (5 / 4 : ℝ) ^ N)
      atTop (𝓝 ‖(Real.log 2 : ℂ) * evalP p‖) := by
  simpa only [norm_div, norm_pow, Complex.norm_ofNat] using
    (brRead_diagonal_limit p k hk).norm

theorem brRead_diagonal_zero (p : Poly) (hp : Relation p) (k : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => brRead (brCentered (k N) * p) N) atTop (𝓝 0) := by
  simpa only [(relation_iff_eval_eq_zero p).mp hp, mul_zero, zero_mul, sub_zero] using
    brRead_diagonal_error p k hk

theorem brRead_diagonal_atTop (p : Poly) (hp : ¬ Relation p) (k : ℕ → ℕ)
    (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => ‖brRead (brCentered (k N) * p) N‖) atTop atTop := by
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hc := norm_pos_iff.mpr (mul_ne_zero hlog (mt (relation_iff_eval_eq_zero p).mpr hp))
  have ht := (brRead_diagonal_norm_limit p k hk).pos_mul_atTop hc
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4))
  refine ht.congr' ?_
  filter_upwards with N
  rw [div_mul_cancel₀ _ (by positivity : (5 / 4 : ℝ) ^ N ≠ 0)]

end Secondgen.Admission
