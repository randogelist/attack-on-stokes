import CollatzReciprocal20.Spine.Binomial

/-! Probability of a large count before the 2-adic run length.
This is unconditional on the proposed run, as required for a union bound. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 8000000

def earlyWords (L : ℕ) : Finset (BWord (2*L)) :=
  univ.filter (fun w => 4^L ≤ 3^(wordOnes w + 1))

theorem early_weight {L S : ℕ} (h : 4^L ≤ 3^(S+1)) :
    (8/5:ℝ)^L ≤ (3/2:ℝ)^(S+1) := by
  have he : 6*L ≤ 5*(S+1) := by
    have hc : (3:ℕ)^(6*L) ≤ 3^(5*(S+1)) := by
      calc
        _ = (3^6)^L := pow_mul _ _ _
        _ ≤ (4^5)^L := Nat.pow_le_pow_left (by decide) _
        _ = (4^L)^5 := by rw [← pow_mul, Nat.mul_comm 5 L, pow_mul]
        _ ≤ (3^(S+1))^5 := Nat.pow_le_pow_left h _
        _ = _ := by rw [← pow_mul, Nat.mul_comm (S+1)]
    by_contra! hlt
    exact (not_lt_of_ge hc) (Nat.pow_lt_pow_right (by decide : 1 < 3) hlt)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  calc
    _ = ((8/5:ℝ)^5)^L := by rw [← pow_mul, Nat.mul_comm L 5, pow_mul]
    _ ≤ ((3/2:ℝ)^6)^L := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = (3/2:ℝ)^(6*L) := (pow_mul _ _ _).symm
    _ ≤ (3/2:ℝ)^(5*(S+1)) := pow_le_pow_right₀ (by norm_num) he
    _ = _ := by rw [Nat.mul_comm 5 (S+1), pow_mul]

theorem early_probability (L : ℕ) :
    ((earlyWords L).card : ℝ) / 4^L ≤ 3/2 * (125/128:ℝ)^L := by
  have hw : ((earlyWords L).card : ℝ) * (8/5:ℝ)^L ≤
      (3/2) * (1+3/2 : ℝ)^(2*L) := by
    calc
      _ = ∑ _w ∈ earlyWords L, (8/5:ℝ)^L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ earlyWords L, (3/2:ℝ)^(wordOnes w+1) :=
        sum_le_sum (fun w hw => early_weight (mem_filter.mp hw).2)
      _ ≤ ∑ w : BWord (2*L), (3/2:ℝ)^(wordOnes w+1) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = _ := by
        rw [← bxm_word_weight (3/2) (2*L), mul_sum]
        refine sum_congr rfl ?_
        intro w _
        exact pow_succ' _ _
  apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)^L)).mpr
  apply le_of_mul_le_mul_right _ (show 0 < (8/5:ℝ)^L by positivity)
  refine hw.trans (le_of_eq ?_)
  rw [pow_mul, mul_assoc (3/2:ℝ) ((125/128:ℝ)^L), ← mul_pow, mul_assoc, ← mul_pow]
  norm_num

end CollatzRS20
