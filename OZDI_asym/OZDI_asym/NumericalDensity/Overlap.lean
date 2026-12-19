import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! # Counting overlaps of translates of a finite interval -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

/-- At a fixed offset, distinct starts hit distinct members of A. -/
theorem window_sum_le (A S : Finset ℕ) (L : ℕ) :
    (∑ r ∈ S, ((Finset.range L).filter (fun j => r + j ∈ A)).card) ≤ L * A.card := by
  calc
    _ = ∑ j ∈ Finset.range L, (S.filter (fun r => r + j ∈ A)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j ∈ Finset.range L, A.card := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hinj : Function.Injective (fun r : ℕ => r + j) :=
        fun _ _ h => Nat.add_right_cancel h
      rw [← Finset.card_image_of_injective (S.filter (fun r => r + j ∈ A)) hinj]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hr).2
    _ = L * A.card := by rw [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]

/-- If A occupies at least half of every window in the family, then
the number of starts is at most twice the size of A. -/
theorem half_count (A S : Finset ℕ) (L : ℕ) (hL : 0 < L)
    (h : ∀ r ∈ S, L ≤ 2 * ((Finset.range L).filter (fun j => r + j ∈ A)).card) :
    S.card ≤ 2 * A.card := by
  refine Nat.le_of_mul_le_mul_left ?_ hL
  calc
    L * S.card = ∑ _r ∈ S, L := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ r ∈ S, 2 * ((Finset.range L).filter (fun j => r + j ∈ A)).card :=
      Finset.sum_le_sum h
    _ = 2 * (∑ r ∈ S, ((Finset.range L).filter (fun j => r + j ∈ A)).card) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (L * A.card) := Nat.mul_le_mul_left 2 (window_sum_le A S L)
    _ = L * (2 * A.card) := Nat.mul_left_comm 2 L A.card

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
