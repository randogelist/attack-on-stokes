import PreLean.Spine.Admission.PAHVRBRExpansion
import PreLean.Spine.Admission.PAHVRBRDifferenceJet
import PreLean.Spine.Admission.PAHVRBRDifferenceRow

/-!
# A divided difference of centered readings

The two readings share the finite input at stage N. The term from 2
therefore cancels before division, even for arbitrarily large indices.
The term from 3 measures both the gradient response and the value of p.
-/

noncomputable section

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

def brDifference (p : Poly) (k l : ℕ → ℕ) (N : ℕ) : ℂ :=
  (brRead (brCentered (k N) * p) N - brRead (brCentered (l N) * p) N) /
    ((4 / 9 : ℂ) ^ (k N) - (4 / 9 : ℂ) ^ (l N))

private def brCommon (p : Poly) (N : ℕ) : ℂ :=
  aeval (ahvrExplicitInput N) p * ((Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N)

private def brMain (p : Poly) (N : ℕ) : ℂ :=
  (8 / 27 : ℂ) * (brExact p N + (Real.log 3 : ℂ) * evalP p * (10 / 9 : ℂ) ^ N)

private theorem brOne_error (p : Poly) (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => (brRead (brCentered (k N) * p) N - brCommon p N) /
      (4 / 9 : ℂ) ^ (k N) - brMain p N) atTop (𝓝 0) := by
  have hj := (brDifferenceJet_limit k hk).mul (brRead_div_five_four p)
  have hr := (brRead_eval_limit p).mul (brDifferenceRow_limit k hk)
  have he : Tendsto (fun N => brRead p N - brExact p N) atTop (𝓝 0) :=
    ahvrFiniteBinomial_error ahvrExplicitInput_accuracy p.vars p
  have hv := brRead_value_error p (10 / 9) (by norm_num [norm_div, Complex.norm_ofNat])
  have ht := ((hj.add hr).add (he.const_mul (8 / 27 : ℂ))).add
    (hv.const_mul ((8 / 27 : ℂ) * (Real.log 3 : ℂ)))
  simp only [mul_zero, zero_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have hmul : brRead (brCentered (k N) * p) N =
      aeval (ahvrExplicitInput N) (brCentered (k N)) * brRead p N +
      aeval (ahvrExplicitInput N) p * brRead (brCentered (k N)) N :=
    ahvrFiniteBinomial_mul_vars _ _ _ _
  have hcancel (b c : ℂ) : (5 / 4 : ℂ) ^ N * b * (c / (5 / 4 : ℂ) ^ N) = b * c := by
    rw [mul_comm _ b, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero N (by norm_num))]
  rw [hcancel, hmul, brCommon, brMain]
  ring

private theorem brDiff_bound (a b w v x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ‖y‖ ≤ ‖x‖ / 2) :
    ‖(a - b) / (x - y) - v‖ ≤ 2 * (‖(a - w) / x - v‖ + ‖(b - w) / y - v‖) := by
  have hh := norm_sub_norm_le x y
  have hd : 0 < ‖x - y‖ := by linarith [norm_pos_iff.mpr hx]
  have hxy := norm_pos_iff.mp hd
  have he : (a - b) / (x - y) - v =
      (((a - w) / x - v) * x - ((b - w) / y - v) * y) / (x - y) := by
    rw [sub_mul _ _ x, div_mul_cancel₀ _ hx, sub_mul _ _ y, div_mul_cancel₀ _ hy]
    field_simp
    <;> ring
  rw [he, norm_div, div_le_iff₀ hd]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖(a - w) / x - v‖ * (2 * ‖x - y‖) + ‖(b - w) / y - v‖ * (2 * ‖x - y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
    _ = _ := by ring

/-- The extra contribution at 3 is present even for a constant polynomial. -/
theorem brDifference_error (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N)
    (hl : ∀ᶠ N in atTop, k N < l N) :
    Tendsto (fun N => brDifference p k l N - (8 / 27 : ℂ) *
      (brExact p N + (Real.log 3 : ℂ) * evalP p * (10 / 9 : ℂ) ^ N)) atTop (𝓝 0) := by
  have hl' : ∀ᶠ N in atTop, N ≤ l N := by
    filter_upwards [hk, hl] with N hN hlt
    exact hN.trans hlt.le
  have ht := ((brOne_error p k hk).norm.add (brOne_error p l hl').norm).const_mul (2 : ℝ)
  simp only [norm_zero, add_zero, mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hl] with N hN
  refine brDiff_bound _ _ (brCommon p N) (brMain p N) _ _
    (pow_ne_zero (k N) (by norm_num : (4 / 9 : ℂ) ≠ 0))
    (pow_ne_zero (l N) (by norm_num : (4 / 9 : ℂ) ≠ 0)) ?_
  simp only [norm_pow, norm_div, Complex.norm_ofNat]
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num)
    (show k N + 1 ≤ l N from hN)).trans ?_
  rw [pow_succ, div_eq_mul_one_div ((4 / 9 : ℝ) ^ k N) 2]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

/-- The correction uses the first of the same two finite readings. -/
def brAdjusted (p : Poly) (k l : ℕ → ℕ) (N : ℕ) : ℂ :=
  brDifference p k l N - (8 / 27 : ℂ) * ((Real.log 3 : ℂ) / (Real.log 2 : ℂ)) *
    (8 / 9 : ℂ) ^ N * brRead (brCentered (k N) * p) N

theorem brAdjusted_error (p : Poly) (k l : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N)
    (hl : ∀ᶠ N in atTop, k N < l N) :
    Tendsto (fun N => brAdjusted p k l N - (8 / 27 : ℂ) * brExact p N) atTop (𝓝 0) := by
  have hsmall := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num [norm_div, Complex.norm_ofNat] : ‖(8 / 9 : ℂ)‖ < 1)
  have hc := (hsmall.mul (brRead_diagonal_error p k hk)).const_mul
    ((8 / 27 : ℂ) * ((Real.log 3 : ℂ) / (Real.log 2 : ℂ)))
  have ht := (brDifference_error p k l hk hl).sub hc
  simp only [mul_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards with N
  have hlog : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [brAdjusted, show (10 / 9 : ℂ) ^ N = (8 / 9 : ℂ) ^ N * (5 / 4 : ℂ) ^ N by
    rw [← mul_pow]; norm_num]
  field_simp
  <;> ring

end Secondgen.Admission
