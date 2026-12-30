import CollatzReciprocal20.Spine.SparseOrder
import CollatzReciprocal20.Spine.Atom
import CollatzReciprocal20.Spine.EarlyExit

/-! A bound for the fresh bits of a block once the outside bits and
the set of admissible carry residues have been fixed. -/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 1600000

def sparseWords (L g b : ℕ) (records : Finset ℕ) : Finset (BWord (2*L)) :=
  univ.filter (fun w => (b * 3 ^ wordOnes w) % 4^g ∈ records)

theorem sparse_block_square {L g b : ℕ} (hg : 2 ≤ g) (hb : ¬ 4 ∣ b)
    (hL : 2 * L < 2 ^ (2*g-3)) (records : Finset ℕ) :
    (L+1) * (sparseWords L g b records).card^2 ≤ records.card^2 * (4^L)^2 := by
  let code := fun i : ℕ => (b * 3^i) % 4^g
  let s := (range (2*L+1)).filter (fun i => code i ∈ records)
  have hc : sparseWords L g b records ⊆ s.biUnion (prefixLevel (2*L)) := by
    intro w hw
    refine mem_biUnion.mpr ⟨wordOnes w, mem_filter.mpr ⟨?_, (mem_filter.mp hw).2⟩, ?_⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (wordOnes_le w))
    · exact mem_filter.mpr ⟨mem_univ w, rfl⟩
  have hn : (sparseWords L g b records).card ≤ ∑ i ∈ s, (prefixLevel (2*L) i).card :=
    (card_le_card hc).trans (by apply Finset.card_biUnion_le)
  refine (Nat.mul_le_mul_left (L+1) (Nat.pow_le_pow_left hn 2)).trans ?_
  apply sparse_count_bound L s records code (fun i hi => (mem_filter.mp hi).2)
  apply (bxm_sparse_injective hg hb hL).mono
  intro i hi
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

/-- Integer probability budget for an arbitrary finite set of residues. -/
theorem sparse_block_bound {L g b K : ℕ} (hg : 2 ≤ g) (hb : ¬ 4 ∣ b)
    (hL : 2 * L < 2 ^ (2*g-3)) (records : Finset ℕ)
    (hk : (K * records.card)^2 ≤ L+1) :
    K * (sparseWords L g b records).card ≤ 4^L := by
  have h := sparse_block_square hg hb hL records
  have he : (L+1) * (K * (sparseWords L g b records).card)^2 ≤ (L+1) * (4^L)^2 := by
    calc
      _ = K^2 * ((L+1) * (sparseWords L g b records).card^2) := by ring
      _ ≤ K^2 * (records.card^2 * (4^L)^2) := Nat.mul_le_mul_left _ h
      _ = (K * records.card)^2 * (4^L)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hs := Nat.le_of_mul_le_mul_left he (Nat.succ_pos L)
  by_contra! hlt
  exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left hlt (by decide : (2:ℕ) ≠ 0))

end CollatzRS20
