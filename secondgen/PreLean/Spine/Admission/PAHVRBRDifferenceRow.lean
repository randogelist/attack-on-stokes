import PreLean.Spine.Admission.PAHVRBRCentered
import PreLean.Spine.Admission.PAHVRBRDiagonalRow

/-!
# The next term of the centered binomial row

After removing the integer 2 and dividing by (4/9)^k, the term at 3
has base 10/9. For k ≥ N the terms from integers at least 4 have a
common geometric bound with base (9/16)(17/16) = 153/256.
-/

namespace Secondgen.Admission

open Filter BRRow
open scoped Topology

private theorem scaledTerm_two (k N : ℕ) :
    scaledTerm k N 2 / (4 / 9 : ℂ) ^ k = (Real.log 3 : ℂ) / 27 * (10 / 9 : ℂ) ^ N := by
  have hΛ : ArithmeticFunction.vonMangoldt (2 + 1) = Real.log 3 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have hw : (GP.weight 2 : ℂ) = 1 / 27 := by norm_num [GP.weight]
  have h4 : ((4 * point 2 : ℝ) : ℂ) = 4 / 9 := by norm_num [point]
  have h5 : ((1 + point 2 : ℝ) : ℂ) = 10 / 9 := by norm_num [point]
  have hne : (4 / 9 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [scaledTerm, rowAtom, hΛ, hw, h4, h5, ← div_mul_eq_mul_div,
    mul_div_cancel_right₀ _ hne, ← div_eq_mul_one_div]

private theorem difference_term_bound {k N n : ℕ} (hk : N ≤ k) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    ‖scaledTerm k N n / (4 / 9 : ℂ) ^ k‖ ≤ ‖rowAtom n‖ * (153 / 256 : ℝ) ^ N := by
  by_cases h0 : n = 0
  · subst n
    simp [scaledTerm, rowAtom, ArithmeticFunction.vonMangoldt_apply_one]
  have hp := (point_mem n).1
  have hu : point n ≤ 1 / 16 :=
    (point_strictAnti.antitone (by omega : 3 ≤ n)).trans_eq (by norm_num [point])
  have h₁ : ‖((4 * point n : ℝ) : ℂ) / (4 / 9 : ℂ)‖ ≤ 9 / 16 := by
    rw [norm_div, Complex.norm_of_nonneg (by positivity : 0 ≤ 4 * point n),
      norm_div, Complex.norm_ofNat, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
    linarith
  have h₂ : ‖((1 + point n : ℝ) : ℂ)‖ ≤ 17 / 16 := by
    rw [Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + point n)]
    linarith
  rw [scaledTerm, ← div_mul_eq_mul_div, mul_div_assoc, ← div_pow,
    norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he := (pow_le_pow_left₀ (norm_nonneg _) h₁ k).trans
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 9 / 16) (by norm_num) hk)
  refine (mul_le_mul he (pow_le_pow_left₀ (norm_nonneg _) h₂ N)
    (pow_nonneg (norm_nonneg _) N) (by positivity)).trans_eq ?_
  rw [← mul_pow, show (9 / 16 : ℝ) * (17 / 16) = 153 / 256 by norm_num]

theorem brDifferenceRow_bound {k N : ℕ} (hk : N ≤ k) (hN : 2 < N) :
    ‖(brRead (brCentered k) N - (Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N) /
        (4 / 9 : ℂ) ^ k - (8 / 27 : ℂ) * (Real.log 3 : ℂ) * (10 / 9 : ℂ) ^ N‖ ≤
      8 * ((∑' n, ‖rowAtom n‖) * (153 / 256 : ℝ) ^ N) := by
  have h1 : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have h2 : 2 ∈ (Finset.range N).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr hN⟩
  have he : brRead (brCentered k) N - (Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N =
      8 * ∑ n ∈ (Finset.range N).erase 1, scaledTerm k N n := by
    rw [brRead_centered, brRead, scaled_row, ← Finset.sum_erase_add _ _ h1, scaledTerm_one]
    ring
  have he' : (brRead (brCentered k) N - (Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N) /
        (4 / 9 : ℂ) ^ k - (8 / 27 : ℂ) * (Real.log 3 : ℂ) * (10 / 9 : ℂ) ^ N =
      8 * ∑ n ∈ ((Finset.range N).erase 1).erase 2, scaledTerm k N n / (4 / 9 : ℂ) ^ k := by
    rw [he, mul_div_assoc, ← Finset.sum_erase_add _ _ h2, add_div, scaledTerm_two,
      ← Finset.sum_div]
    ring
  rw [he', norm_mul, Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 8)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ ((Finset.range N).erase 1).erase 2, ‖rowAtom n‖ * (153 / 256 : ℝ) ^ N := by
      refine Finset.sum_le_sum ?_
      intro n hn
      obtain ⟨hne, hn'⟩ := Finset.mem_erase.mp hn
      exact difference_term_bound hk (Finset.mem_erase.mp hn').1 hne
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (rowAtom_summable.sum_le_tsum _ (fun _ _ => norm_nonneg _)) (by positivity)

theorem brDifferenceRow_limit (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => ((brRead (brCentered (k N)) N - (Real.log 2 : ℂ) * (5 / 4 : ℂ) ^ N) /
      (4 / 9 : ℂ) ^ (k N)) - (8 / 27 : ℂ) * (Real.log 3 : ℂ) * (10 / 9 : ℂ) ^ N)
      atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (153 / 256 : ℝ)) (by norm_num)).const_mul (∑' n, ‖rowAtom n‖)
  have h8 := ht.const_mul (8 : ℝ)
  rw [mul_zero, mul_zero] at h8
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h8
  filter_upwards [hk, eventually_gt_atTop (2 : ℕ)] with N hₖ hN
  exact brDifferenceRow_bound hₖ hN

end Secondgen.Admission
