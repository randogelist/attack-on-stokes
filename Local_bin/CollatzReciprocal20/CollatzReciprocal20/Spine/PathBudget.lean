import CollatzReciprocal20.Spine.CleanBlock
import CollatzReciprocal20.Spine.CarryCongruence

/-! Local carry records from actual shortfall words. Each internal
nonzero carry is charged to a hit at one of its two endpoints. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 2200000

private theorem portion_le (f : ℕ → ℕ) {u g d : ℕ} (h : u+g ≤ d) :
    (∑ j ∈ range g, f (u+j)) ≤ ∑ j ∈ range d, f j := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => Nat.zero_le _))
  rw [sum_range_add]
  exact Nat.le_add_left _ _

variable {D : ℕ} [NeZero D]

theorem pathCarry_six (a d : ℕ) (w : BWord (2*d)) (j : ℕ) :
    |pathCarry D a d w j| ≤ 6 := by
  have hh : (pathCarry D a d w j).natAbs ≤ 6 := phaseCarry_abs_le (D := D) a (d-j-2)
    (quotaState d (d,1) w j).2 (quotaPairAt d w j)
  rw [abs_le]
  omega

theorem pathCarry_count (a d u g : ℕ) (w : BWord (2*d)) (hg : u+g < d) :
    (∑ j ∈ range g, if pathCarry D a d w (u+j) = 0 then 0 else 1) ≤
      2 * quotaHits D a d (d,1) w := by
  let f := fun j => middleHit D a (quotaState d (d,1) w j)
  have he : quotaHits D a d (d,1) w = ∑ j ∈ range d, f j := by
    rw [quotaHits_sum, ← Fin.sum_univ_eq_sum_range f d]
  rw [he, two_mul]
  refine le_trans ?_ (add_le_add (portion_le f (show u+g ≤ d by omega))
    (portion_le f (show u+1+g ≤ d by omega)))
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have hj' := mem_range.mp hj
  rw [show u+1+j = (u+j)+1 by omega]
  by_cases h : f (u+j) = 0
  · by_cases h' : f (u+j+1) = 0
    · rw [path_carry_small (D := D) a d w (u+j) (by omega) h h', if_pos rfl]
      exact Nat.zero_le _
    · split <;> omega
  · split <;> omega

theorem pathCarry_record (a d M u g : ℕ) (w : BWord (2*d)) (hg : u+g < d)
    (hs : quotaHits D a d (d,1) w < M) :
    carryRecordOf (pathCarry D a d w) u g ∈ carryRecords g (2*M+1) := by
  apply carryRecordOf_mem _ _ _ _ (fun j _ => pathCarry_six a d w _)
  exact (pathCarry_count a d u g w hg).trans (by omega)

/-- Exact transport over a full zero run, including length zero. -/
theorem path_zero_run (a d u g : ℕ) (w : BWord (2*d)) (hg : u+g < d)
    (hz : ∀ j < g, pathCarry D a d w (u+j) = 0) :
    (4:ℤ)^g * pathPhase D a d w (u+g) =
      (3:ℤ)^(∑ j ∈ range g, (quotaPairAt d w (u+j)).val) * pathPhase D a d w u := by
  induction g with
  | zero => simp
  | succ g ih =>
    have he := path_recurrence (D := D) a d w (u+g) (by omega)
    rw [hz g (by omega), mul_zero, add_zero] at he
    rw [pow_succ (4 : ℤ) g, ← Nat.add_assoc u g 1, mul_assoc, he, mul_left_comm,
      ih (by omega) (fun j hj => hz j (by omega)), sum_range_succ, pow_add]
    ring

end CollatzRS20
