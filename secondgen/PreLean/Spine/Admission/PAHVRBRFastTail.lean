import PreLean.Spine.Admission.PAHVRBRExpansion

/-!
# A moving cutoff for the exact binomial response

At shift −1 the absolute Dirichlet series supplies one extra power of
the integer. Beyond 4^N it absorbs both the binomial base and the
additional factor 2^N.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

private theorem weighted_beta_summable (p : Poly) :
    Summable (fun n : ℕ => ‖mangoldtBeta p.vars p n‖ * ((n + 1 : ℕ) : ℝ)) := by
  have hs := (ahvr_hasSum p.vars p (-1) (by norm_num)).summable
  simpa only [Complex.cpow_neg_one, div_inv_eq_mul, norm_mul, norm_natCast] using
    (summable_norm_iff.mpr hs)

theorem brFastTail_bound (p : Poly) (N M : ℕ) (hM : 4 ^ N ≤ M) :
    ‖(2 : ℂ) ^ N * (brExact p N - brPrefix p M N)‖ ≤
      ∑' n : ℕ, ‖mangoldtBeta p.vars p (n + M)‖ * ((n + M + 1 : ℕ) : ℝ) := by
  have ht := ((hasSum_nat_add_iff' M).mpr (ahvrBinomial_hasSum p.vars p N)).mul_left
    ((2 : ℂ) ^ N)
  refine ht.norm_le_of_bounded
    ((summable_nat_add_iff M).mpr (weighted_beta_summable p)).hasSum ?_
  intro n
  have hp := (point_mem (n + M)).1
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_two,
    Complex.norm_of_nonneg (add_nonneg zero_le_one hp), mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ (4 : ℝ) ^ N := pow_le_pow_left₀ (by positivity)
      (by linarith [(point_mem (n + M)).2]) N
    _ ≤ _ := by exact_mod_cast (show 4 ^ N ≤ n + M + 1 by omega)

theorem brFastTail_limit (p : Poly) :
    Tendsto (fun N => (2 : ℂ) ^ N * (brExact p N - brPrefix p (4 ^ N) N))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := (tendsto_sum_nat_add
    (fun n : ℕ => ‖mangoldtBeta p.vars p n‖ * ((n + 1 : ℕ) : ℝ))).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ)))
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N => brFastTail_bound p N (4 ^ N) le_rfl) ht

theorem brFastPrefix_limit (p : Poly) :
    Tendsto (fun N => brPrefix p (4 ^ N) N / (2 : ℂ) ^ N) atTop (𝓝 0) := by
  have he : Tendsto (fun N => (brExact p N - brPrefix p (4 ^ N) N) / (2 : ℂ) ^ N)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp (brFastTail_limit p))
    intro N
    rw [norm_div, norm_mul, norm_pow, Complex.norm_two]
    have hN : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
    exact (div_le_self (norm_nonneg _) hN).trans (le_mul_of_one_le_left (norm_nonneg _) hN)
  simpa only [brExact, sub_div, sub_sub_cancel, sub_zero] using
    (ahvrBinomial_div_two_pow p.vars p).sub he

end Secondgen.Admission
