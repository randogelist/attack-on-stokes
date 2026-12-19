import PreLean.Spine.Admission.PAHVRBRCentered

/-!
# The first surviving term of the centered value

The integer 3 supplies the scale (4 / 9)^k and the constant 8 / 27.
This controls multiplication even when the binomial stage grows with k.
-/

namespace Secondgen.Admission

open Filter
open scoped Topology

theorem brCentered_third_term :
    Tendsto (fun k : ℕ => evalP (brCentered k) / (4 / 9 : ℂ) ^ k)
      atTop (𝓝 (8 / 27 : ℂ)) := by
  let b (n : ℕ) := (GP.weight n : ℂ) - (if n = 0 then 1 else 0) -
    (if n = 1 then 1 / 8 else 0)
  have hs (k : ℕ) : HasSum (fun n => b n * (point n : ℂ) ^ k)
      (zetaJet (k, 0) - 1 - 1 / 8 * (point 1 : ℂ) ^ k) := by
    refine (((oddZeta_weight_hasSum k).sub (hasSum_ite_eq (0 : ℕ) (1 : ℂ))).sub
      (hasSum_ite_eq (1 : ℕ) (1 / 8 * (point 1 : ℂ) ^ k))).congr_fun ?_
    intro n
    by_cases h0 : n = 0
    · subst n
      simp [b, point]
    by_cases h1 : n = 1
    · subst n
      simp [b, sub_mul]
    simp [b, h0, h1]
  have hb : Summable (fun n => ‖b n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (hs 0).summable
  have hzero (n : ℕ) (hn : n < 2) : b n = 0 := by
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num [b, GP.weight]
  have hfirst : b 2 = 1 / 27 := by norm_num [b, GP.weight]
  have ht := (gp_leading_limit b hb 2 hzero).const_mul (8 : ℂ)
  rw [hfirst, show (8 : ℂ) * (1 / 27) = 8 / 27 by ring] at ht
  refine ht.congr' ?_
  filter_upwards with k
  have hx : (point 1 : ℂ) = (4 : ℂ)⁻¹ := by norm_num [point]
  have hy : (point 2 : ℂ) = (9 : ℂ)⁻¹ := by norm_num [point]
  rw [(hs k).tsum_eq, evalP, brCentered_eval, hx, hy, inv_pow, inv_pow, div_pow]
  field_simp
  <;> ring

/-- The factor 2^N is absorbed even for the slowest permitted schedule. -/
theorem brCentered_two_pow (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => (2 : ℂ) ^ N * evalP (brCentered (k N))) atTop (𝓝 0) := by
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono' atTop hk tendsto_id
  have he : Tendsto (fun N => (2 : ℂ) ^ N * (4 / 9 : ℂ) ^ (k N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num))
    filter_upwards [hk] with N hN
    rw [norm_mul, norm_pow, norm_pow, norm_div, Complex.norm_ofNat,
      Complex.norm_ofNat, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num) hN)
      (by positivity : 0 ≤ (2 : ℝ) ^ N)).trans ?_
    rw [← mul_pow, show (2 : ℝ) * (4 / 9) = 8 / 9 by norm_num]
  have ht := he.mul (brCentered_third_term.comp hkt)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards with N
  simp only [Function.comp_apply]
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (4 / 9 : ℂ) ≠ 0))]

end Secondgen.Admission
