import CollatzDeltaOne.PrimeTransfer.Prices.BidGrid

/-!
The finite form of the stage balance in Prices §3. Choose just one
failed index for each distinct residue. Its geometric payment covers
all of that residue's smaller failed bids, even at a finite cutoff.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Prices
open Filter Finset Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 50000

def rate : ℝ := 1 + 1/262144

theorem rate_gt : 1 < rate := by norm_num [rate]

/-- c is the scaled share of a single residue. The bound is needed
only for batches of distinct residues with one failing lift each. -/
structure Batch (B : ℕ → Finset ℕ) (c budget : ℝ) : Prop where
  nested : ∀ j, B (j+1) ⊆ B j
  balance : ∀ (t : ℕ → ℕ), (∀ z ∈ B 1, 1 ≤ t z ∧ z ∈ B (t z)) →
    (∑ z ∈ B 1, c * (1-(rate⁻¹)^(t z))) ≤ budget

private theorem payments (k : ℕ) :
    ∑ j ∈ range k, bidWeight rate (j+1) = 1-(rate⁻¹)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, bidWeight_succ (zero_lt_one.trans rate_gt), pow_succ]
    ring

namespace Batch

variable {B : ℕ → Finset ℕ} {c budget : ℝ} (a : Batch B c budget)

include a in
theorem paid (hc : 0 ≤ c) (n : ℕ) :
    (∑ j ∈ range n, bidWeight rate (j+1) * (c * ((B (j+1)).card : ℝ))) ≤ budget := by
  classical
  let I (z : ℕ) := (range n).filter (fun j => z ∈ B (j+1))
  let J (z : ℕ) := insert 0 (I z)
  have hn (z : ℕ) : (J z).Nonempty := ⟨0,mem_insert_self _ _⟩
  let t (z : ℕ) := (J z).max' (hn z) + 1
  have ht (z : ℕ) (hz : z ∈ B 1) : 1 ≤ t z ∧ z ∈ B (t z) := by
    refine ⟨Nat.succ_pos _, ?_⟩
    have hm := max'_mem (J z) (hn z)
    unfold t
    rcases mem_insert.mp hm with he | he
    · rw [he]; exact hz
    · exact (mem_filter.mp he).2
  have sub (j : ℕ) : B (j+1) ⊆ B 1 := by
    induction j with
    | zero => exact Subset.rfl
    | succ j ih => exact Subset.trans (a.nested _) ih
  refine le_trans ?_ (a.balance t ht)
  calc
    _ = ∑ j ∈ range n, ∑ z ∈ B 1, if z ∈ B (j+1) then c * bidWeight rate (j+1) else 0 := by
      refine sum_congr rfl ?_
      intro j _
      have hset : (B 1).filter (fun z => z ∈ B (j+1)) = B (j+1) := by
        ext z
        rw [mem_filter]
        exact ⟨And.right, fun hz => ⟨sub j hz, hz⟩⟩
      rw [← sum_filter, hset, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro z _
      rw [← sum_filter, ← mul_sum, ← payments]
      apply mul_le_mul_of_nonneg_left _ hc
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        exact mem_range.mpr (Nat.lt_succ_of_le (le_max' (J z) j (mem_insert_of_mem hj)))
      · exact fun _ _ _ => bidWeight_nonneg rate_gt _

end Batch

#print axioms Batch.paid

end CollatzDeltaOne.PrimeTransfer.Prices
end
