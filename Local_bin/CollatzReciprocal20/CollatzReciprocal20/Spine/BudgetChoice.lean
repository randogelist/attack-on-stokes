import CollatzReciprocal20.Spine.CarryBudget

/-! Simultaneous choice of a block length for a prescribed error.
No rank, modulus or frequency occurs in the choice. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 1500000

noncomputable def earlyMass (L : ℕ) : ℝ := ((earlyWords L).card : ℝ) / 4^L

theorem early_tail (L n : ℕ) :
    (∑ j ∈ range n, earlyMass (L+j)) ≤ 64 * (125/128:ℝ)^L := by
  induction n generalizing L with
  | zero => rw [sum_range_zero]; positivity
  | succ n ih =>
    rw [sum_range_succ', Nat.add_zero]
    have ht : (∑ j ∈ range n, earlyMass (L+(j+1))) ≤ 64 * (125/128:ℝ)^(L+1) := by
      refine le_trans (le_of_eq ?_) (ih (L+1))
      refine sum_congr rfl ?_
      intro j _
      rw [show L+(j+1) = L+1+j by omega]
    refine (add_le_add ht (early_probability L)).trans (le_of_eq ?_)
    rw [pow_succ]
    ring

private theorem pow_dominates (g : ℕ) : g ≤ 4^g := by
  induction g with
  | zero => exact Nat.zero_le _
  | succ g ih =>
    rw [pow_succ]
    have hp : 0 < (4:ℕ)^g := by positivity
    omega

theorem simultaneous_budget (J K : ℕ) :
    ∃ g : ℕ, (∀ n : ℕ, (K:ℝ) * (∑ j ∈ range n, earlyMass (4^g+j)) ≤ 1) ∧
      ∀ b : ℕ, ¬4 ∣ b → ∀ S : Finset ℕ, S.card ≤ recordBudget (g+3) J →
        K * (sparseWords (4^g) (g+3) b S).card ≤ 4^(4^g) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 125/128) (by norm_num : (125/128:ℝ) < 1)
  have he := ht.const_mul ((K:ℝ) * 64)
  rw [mul_zero] at he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1
    (he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let g := T + 27 * K * 24^J
  refine ⟨g,?_,?_⟩
  · intro n
    have hg : T ≤ 4^g := (show T ≤ g by dsimp [g]; omega).trans
      (pow_dominates g)
    refine (mul_le_mul_of_nonneg_left (early_tail (4^g) n) (Nat.cast_nonneg K)).trans ?_
    rw [← mul_assoc]
    exact (hT _ hg).le
  · intro b hb S hS
    exact sparse_budget (show 27*K*24^J ≤ g+3 by dsimp [g]; omega) hb S hS

end CollatzRS20
