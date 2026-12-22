import URHConditional.main
import Mathlib

/-! Two-node inequalities for the original rational samples. -/
set_option autoImplicit false
namespace URHConditional.Pivot

private theorem pair_harmonic_step (j : ℕ) :
    URHConditional.harmonic (6 + (j + 1)) =
      1 / (7 + (j : ℚ)) + URHConditional.harmonic (6 + j) := by
  have h : Finset.Icc 1 (6 + (j + 1)) =
      insert (7 + j) (Finset.Icc 1 (6 + j)) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : 7 + j ∉ Finset.Icc 1 (6 + j) := by
    simp only [Finset.mem_Icc]
    omega
  unfold URHConditional.harmonic
  rw [h, Finset.sum_insert hn]
  norm_num

private theorem pair_harmonic_bounds (i j : ℕ) (hij : i ≤ j) :
    URHConditional.harmonic (6 + i) ≤ URHConditional.harmonic (6 + j) ∧
      (11 + 2 * (i : ℚ)) *
          (URHConditional.harmonic (6 + j) - URHConditional.harmonic (6 + i)) ≤
        (11 + 2 * (j : ℚ)) - (11 + 2 * (i : ℚ)) := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      simp
    have hle : i ≤ j := by omega
    obtain ⟨hl, hu⟩ := ih hle
    have hq : (i : ℚ) ≤ j := by exact_mod_cast hle
    have hs : (11 + 2 * (i : ℚ)) * (1 / (7 + (j : ℚ))) ≤ 2 := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      linarith only [hq]
    rw [pair_harmonic_step, Nat.cast_succ]
    constructor
    · exact hl.trans (le_add_of_nonneg_left (by positivity))
    · linear_combination hu + hs

private theorem pair_harmonic_lower (i : ℕ) :
    2 ≤ URHConditional.harmonic (6 + i) := by
  refine le_trans ?_ (pair_harmonic_bounds 0 i (Nat.zero_le _)).1
  have he : Finset.Icc 1 (6 : ℕ) = {1, 2, 3, 4, 5, 6} := by decide
  norm_num [URHConditional.harmonic, he, Finset.sum_insert]

private theorem pair_weighted_error (u x : ℚ) (hu : 0 ≤ u) (h : u * |x| ≤ 32) :
    -32 ≤ u * x ∧ u * x ≤ 32 := by
  apply abs_le.mp
  rwa [abs_mul, abs_of_nonneg hu]

private theorem pair_slopes_aux (u v b x y s t : ℚ)
    (hu : 11 ≤ u) (huv : 2 ≤ v - u) (hb : 60 ≤ b)
    (hx : 2 ≤ x) (hxy : x ≤ y) (hd : u * (y - x) ≤ v - u)
    (hi : u * |s - b * x| ≤ 32) (hj : v * |t - b * y| ≤ 32) :
    0 < s ∧ u * s < v * t ∧ u * t < v * s := by
  have up : 0 < u := by linarith only [hu]
  have vp : 0 < v := by linarith only [hu, huv]
  have bp : 0 ≤ b := by linarith only [hb]
  obtain ⟨ilo, ihi⟩ := pair_weighted_error _ _ up.le hi
  have jlo := (pair_weighted_error _ _ vp.le hj).1
  have jhi := (pair_weighted_error u (t - b * y) up.le
    ((mul_le_mul_of_nonneg_right (by linarith only [huv] : u ≤ v) (abs_nonneg _)).trans hj)).2
  have bx : 2 * b ≤ b * x := by
    rw [mul_comm 2 b]
    exact mul_le_mul_of_nonneg_left hx bp
  have sl : b * x - 3 ≤ s := by
    have h3 : 32 ≤ 3 * u := by linarith only [hu]
    refine le_of_mul_le_mul_left ?_ up
    linear_combination ilo + h3
  have gap : 57 ≤ s - b := by linarith only [sl, bx, hb]
  refine ⟨by linarith only [gap, hb], ?_, ?_⟩
  · have jump := mul_le_mul_of_nonneg_right huv
      (by linarith only [bx, hb] : 0 ≤ b * x)
    have inc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy bp) vp.le
    have wide : 64 < 2 * (b * x) := by linarith only [bx, hb]
    linear_combination jump + inc + wide + ihi + jlo
  · have jump := mul_le_mul_of_nonneg_right huv
      (by linarith only [gap] : 0 ≤ s - b)
    have inc := mul_le_mul_of_nonneg_left hd bp
    have wide : 64 < 2 * (s - b) := by linarith only [gap]
    linear_combination jump + inc + wide + ilo + jhi

/-- Both sample comparisons needed to factor the two-coordinate determinant. -/
theorem pair_slopes (c : Code) (m i j : ℕ) (hij : i < j) (hb : 60 ≤ c.bias)
    (hi : (11 + 2*(i:ℚ)) * |sample c m i - (c.bias:ℚ) * URHConditional.harmonic (6+i)| ≤ 32)
    (hj : (11 + 2*(j:ℚ)) * |sample c m j - (c.bias:ℚ) * URHConditional.harmonic (6+j)| ≤ 32) :
    0 < sample c m i ∧
    (11 + 2*(i:ℚ)) * sample c m i < (11 + 2*(j:ℚ)) * sample c m j ∧
    (11 + 2*(i:ℚ)) * sample c m j < (11 + 2*(j:ℚ)) * sample c m i := by
  have hs : (i : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast (show i + 1 ≤ j from hij)
  obtain ⟨hxy, hd⟩ := pair_harmonic_bounds i j hij.le
  have hu : 11 ≤ 11 + 2 * (i : ℚ) := le_add_of_nonneg_right (by positivity)
  exact pair_slopes_aux (11 + 2 * (i : ℚ)) (11 + 2 * (j : ℚ)) (c.bias : ℚ)
    (URHConditional.harmonic (6+i)) (URHConditional.harmonic (6+j))
    (sample c m i) (sample c m j) hu
    (by linarith only [hs]) (by exact_mod_cast hb) (pair_harmonic_lower i) hxy hd hi hj

end URHConditional.Pivot

#print axioms URHConditional.Pivot.pair_slopes
