import Mathlib

/-!
Generic finite first-removal ledger, extracted from the project's
SieveLedgerEdges conservation operator. Each point is charged at the
first transition at which it leaves a nested survivor family.
-/

namespace Erdos687FirstRemoval

variable {α : Type*} [DecidableEq α]

/-- Points removed at transition i from a nested survivor sequence. -/
def removal (S : ℕ → Finset α) (i : ℕ) : Finset α :=
  S i \ S (i + 1)

/-- Every removal set is contained in the preceding survivor set. -/
theorem removal_subset (S : ℕ → Finset α) (i : ℕ) :
    removal S i ⊆ S i := by
  intro x hx
  exact (Finset.mem_sdiff.mp hx).1

/-- Exact conservation: final survivors plus all first-removal charges
equal the initial population. No point is double-counted. -/
theorem ledger_conservation (S : ℕ → Finset α) (N : ℕ)
    (hnested : ∀ i < N, S (i + 1) ⊆ S i) :
    (S N).card + (∑ i ∈ Finset.range N, (removal S i).card) =
      (S 0).card := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hstep := Finset.card_sdiff_add_card_eq_card
        (hnested N (Nat.lt_succ_self N))
      simp only [removal] at hstep
      omega

/-- The first-removal sets are pairwise disjoint. -/
theorem removal_pairwise_disjoint (S : ℕ → Finset α)
    (hnested : ∀ i, S (i + 1) ⊆ S i) :
    (Finset.range N).Pairwise (fun i j => Disjoint (removal S i) (removal S j)) := by
  intro i hi j hj hij
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hxi' : x ∈ S (i + 1) := by
    exact (Finset.mem_sdiff.mp hxi).2
  have hchain : S j ⊆ S (i + 1) := by
    have hle : i + 1 ≤ j := by omega
    exact Finset.Subset.trans
      (Finset.subset_rfl)
      (by
        induction j - (i + 1) with
        | zero => simpa
        | succ k ih =>
            exact Finset.Subset.trans ih (hnested (i + 1 + k)))
  exact (Finset.mem_sdiff.mp hxj).2 (hchain hxj |> id)

end Erdos687FirstRemoval
