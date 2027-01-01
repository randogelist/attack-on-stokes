import CollatzDeltaOne.Positive.Windows.Quadratic.Moments

/-! Combine all suffixes of the same weight before taking norms. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Dyadic

open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def block (h : ℕ) (u : Res h) (d k : ℕ) : ℂ :=
  ∑ w ∈ slice d k, ZMod.stdAddChar (u * (offset w : Res h))

private theorem char_norm {h : ℕ} (u : Res h) : ‖ZMod.stdAddChar u‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem block_le (h : ℕ) (u : Res h) (d k : ℕ) :
    ‖block h u d k‖ ≤ ((slice d k).card : ℝ) := by
  unfold block
  refine (norm_sum_le _ _).trans ?_
  simp only [char_norm, sum_const, nsmul_eq_mul, mul_one, le_refl]

private theorem sum_slices (d : ℕ) (f : Word d → ℂ) :
    (∑ w : Word d, f w) = ∑ k ∈ range (d+1), ∑ w ∈ slice d k, f w := by
  simp only [CollatzUniformPrefixBound.slice, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w _
  rw [sum_eq_single (wt w)]
  · simp
  · intro k _ hne
    exact if_neg (Ne.symm hne)
  · intro h
    exact (h (mem_range.mpr (Nat.lt_succ_of_le (wt_le w)))).elim

private def term {h : ℕ} (z : Res h) (i j k x : ℕ) : ℂ :=
  if k = i then ZMod.stdAddChar (z * (3^j * (x : Res h))) else 0

private theorem ft_term (h : ℕ) (z : Res h) (t i j : ℕ) :
    cyclicFT (sMass t h i j) z =
      ∑ w : Word t, term z i j (wt w) (offset w) := by
  rw [sMass_ft_sum, CollatzUniformPrefixBound.slice, sum_filter] <;> rfl

private theorem suffix_part (h : ℕ) (z : Res h) (t i j k x : ℕ) :
    (∑ u : Word t, term z i j (wt u + k) (2^t * x + 3^k * offset u)) =
      if k ≤ i then
        ZMod.stdAddChar (z * 3^j * 2^t * (x : Res h)) *
          cyclicFT (sMass t h (i-k) (j+k)) z
      else 0 := by
  by_cases hk : k ≤ i
  · rw [if_pos hk, ft_term, mul_sum]
    refine sum_congr rfl ?_
    intro u _
    unfold term
    by_cases hw : wt u = i-k
    · rw [if_pos (show wt u + k = i by omega), if_pos hw]
      push_cast
      rw [show z * (3^j * (2^t * (x : Res h) + 3^k * (offset u : Res h))) =
        z * 3^j * 2^t * (x : Res h) + z * (3^(j+k) * (offset u : Res h)) by
          rw [pow_add (3 : Res h) j k]; ring, AddChar.map_add_eq_mul]
    · rw [if_neg (show wt u + k ≠ i by omega), if_neg hw, mul_zero]
  · rw [if_neg hk]
    refine sum_eq_zero ?_
    intro u _
    exact if_neg (show wt u + k ≠ i by omega)

theorem sMass_block (h : ℕ) (z : Res h) (t i j d : ℕ) :
    cyclicFT (sMass (t+d) h i j) z =
      ∑ k ∈ range (d+1), if k ≤ i then
        block h (z * 3^j * 2^t) d k * cyclicFT (sMass t h (i-k) (j+k)) z
      else 0 := by
  rw [ft_term, word_split t d (term z i j), sum_comm, sum_slices d]
  refine sum_congr rfl ?_
  intro k _
  by_cases hk : k ≤ i
  · rw [if_pos hk, block, sum_mul]
    refine sum_congr rfl ?_
    intro w hw
    rw [(mem_slice w).mp hw, suffix_part, if_pos hk]
  · rw [if_neg hk]
    refine sum_eq_zero ?_
    intro w hw
    rw [(mem_slice w).mp hw, suffix_part, if_neg hk]

theorem coeff_block (h : ℕ) (z : Res h) (t i j d : ℕ) :
    coeff h z (t+d) i j * (2 : ℝ)^d ≤
      ∑ k ∈ range (d+1), ‖block h (z * 3^j * 2^t) d k‖ * coeff h z t (i-k) (j+k) := by
  calc
    _ = ‖cyclicFT (sMass (t+d) h i j) z‖ / (2 : ℝ)^t := by
      rw [coeff, pow_add (2 : ℝ) t d]
      field_simp
    _ ≤ _ := by
      rw [sMass_block]
      refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
      rw [sum_div]
      refine sum_le_sum ?_
      intro k _
      by_cases hk : k ≤ i
      · rw [if_pos hk, norm_mul, coeff, mul_div_assoc]
      · rw [if_neg hk, norm_zero, zero_div]
        exact mul_nonneg (norm_nonneg _) (coeff_nonneg _ _ _ _ _)

end CollatzDeltaOne.Positive.Windows.Dyadic
end
