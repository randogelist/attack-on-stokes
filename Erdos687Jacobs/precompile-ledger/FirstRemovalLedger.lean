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
      change (S N \ S (N + 1)).card + (S (N + 1)).card = (S N).card at hstep
      calc
        (S (N + 1)).card +
            ((∑ i ∈ Finset.range N, (removal S i).card) +
              (S N \ S (N + 1)).card)
            = ((S N \ S (N + 1)).card + (S (N + 1)).card) +
                ∑ i ∈ Finset.range N, (removal S i).card := by omega
        _ = (S N).card + ∑ i ∈ Finset.range N, (removal S i).card := by
          rw [hstep]
        _ = (S 0).card := ih (fun i hi => hnested i (Nat.lt_succ_of_lt hi))

end Erdos687FirstRemoval
