/- Adapted from Level.Descent.Density.Cross by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Current

/-! In the permitted interval of odd counts, the signed crossings telescope
against a nonincreasing weight. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical

noncomputable def credit (x t : ℕ) : ℝ :=
  if oddCount x t < 87000 then (if LeftEvent x then 1 else 0)
  else if oddCount x t < 117000 then mark (advance x t) else 0

variable {x t : ℕ} {F : ℕ → Prop}

theorem mark_nonneg (x : ℕ) : 0 ≤ mark x := by unfold mark; split <;> norm_num
theorem mark_cap (x : ℕ) : mark x ≤ 1 := by unfold mark; split <;> norm_num

theorem credit_nonneg (x t : ℕ) : 0 ≤ credit x t := by
  unfold credit mark
  split_ifs <;> norm_num

theorem credit_move (x t : ℕ) :
    (if active (oddCount x t) then mark (advance x t) - mark (advance x (t + 1)) else 0) ≤
      credit x t - credit x (t + 1) := by
  have ht := odd_next x t
  unfold credit
  rcases lt_or_ge (oddCount x t) 87000 with hl | hl
  · rw [ite_eq_right (show ¬active (oddCount x t) from fun h => hl.not_ge h.1),
      ite_eq_left hl]
    by_cases hu : oddCount x (t + 1) < 87000
    · rw [ite_eq_left hu, sub_self]
    have he : oddCount x (t + 1) = 87000 := by omega
    rw [ite_eq_right hu, ite_eq_left (by omega : oddCount x (t + 1) < 117000), sub_nonneg]
    by_cases hm : scale ≤ advance x (t + 1)
    · rw [ite_eq_left (show LeftEvent x from ⟨t + 1,he,hm⟩)]
      exact mark_cap _
    · rw [mark, ite_eq_right hm]
      split <;> norm_num
  rw [ite_eq_right (not_lt.mpr hl), ite_eq_right
    (by omega : ¬oddCount x (t + 1) < 87000)]
  by_cases ha : oddCount x t < 117000
  · rw [ite_eq_left (show active (oddCount x t) from ⟨hl,ha⟩), ite_eq_left ha]
    split
    · exact le_rfl
    · exact sub_le_sub_left (mark_nonneg _) _
  · simp [active, ha, show ¬oddCount x (t + 1) < 117000 by omega]

theorem pay_step (hf : Stable F) (ha : F x) (hx : 0 < x) (t : ℕ) :
    flow F t 0 x ≤ discount x t * credit x t - discount x (t + 1) * credit x (t + 1) := by
  rw [flow_origin hf]
  have hh := mul_le_mul_of_nonneg_left (credit_move x t) (discount_nonneg x t)
  simp only [ha, and_true, mul_ite, mul_zero, mul_sub (discount x t) (credit x t)] at hh ⊢
  exact hh.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (discount_step hx _) (credit_nonneg _ _)) _)

theorem pay_all (hf : Stable F) (ha : F x) (hx : 0 < x) (N : ℕ) :
    ∑ t ∈ range N, flow F (t + 1) 0 x ≤ if LeftEvent x then 1 / (x : ℝ) else 0 := by
  have hp := sum_le_sum (s := range (N + 1)) (fun t _ => pay_step hf ha hx t)
  rw [sum_range_sub' (fun t => discount x t * credit x t), sum_range_succ'] at hp
  have he : flow F 0 0 x = 0 := by simp [flow, charge, active, oddCount]
  rw [he, add_zero] at hp
  refine hp.trans (le_trans (sub_le_self _ (mul_nonneg (discount_nonneg ..)
    (credit_nonneg ..))) ?_)
  simp [discount, credit, gain, advance, oddCount, mul_ite]

end CollatzLocal.Descent
end
