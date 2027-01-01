/- Adapted from Level.Descent.Density.Sum by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Split

/-! Sum over the remaining odd counts, then over the binary times. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

private theorem top_cell (F : ℕ → Prop) (t : ℕ) : oddCell F (t + 1) 116999 = 0 := by
  apply sum_eq_zero
  intro x hx
  have hh := Nat.odd_iff.mp (mem_filter.mp hx).2
  have he : 1 ≤ oddCount x (t + 1) :=
    le_trans (show 1 ≤ oddCount x 1 by simp [oddCount, hh]) (count_mono _ (by omega))
  unfold cell
  rw [exhausted (by omega), mul_zero]

theorem remaining_step (F : ℕ → Prop) (t : ℕ) : remaining F t - remaining F (t + 1) =
    oddCell F (t + 1) 0 := by
  rw [remaining, remaining, ← sum_sub_distrib]
  have h (k : ℕ) : (∑ x ∈ range (span t), cell F t (k + 1) x) -
      (∑ x ∈ range (span (t + 1)), cell F (t + 1) (k + 1) x) =
      oddCell F (t + 1) k - oddCell F (t + 1) (k + 1) := by
    rw [pull_step, ← sum_filter_add_sum_filter_not (range (span (t + 1))) Odd]
    unfold evenCell oddCell
    ring
  simp_rw [h]
  rw [sum_range_sub', top_cell, sub_zero]

theorem receive (F : ℕ → Prop) (N t : ℕ) (ht : t ≤ N) :
    oddCell F t 0 = ∑ x ∈ (range (span N)).filter Odd, flow F t 0 x := by
  unfold oddCell
  simp only [cell, rho_zero, one_mul]
  refine sum_subset (filter_subset_filter Odd (range_mono (span_mono ht))) ?_
  intro x hx hn
  have ho := (mem_filter.mp hx).2
  exact outside (le_of_not_gt fun hl => hn (mem_filter.mpr ⟨mem_range.mpr hl,ho⟩))

theorem received (F : ℕ → Prop) (N : ℕ) :
    remaining F 0 - remaining F N =
      ∑ t ∈ range N, ∑ x ∈ (range (span N)).filter Odd, flow F (t + 1) 0 x := by
  rw [← sum_range_sub' (remaining F)]
  refine sum_congr rfl fun t ht => ?_
  rw [remaining_step, receive _ N _ (mem_range.mp ht)]

end CollatzLocal.Descent
end
