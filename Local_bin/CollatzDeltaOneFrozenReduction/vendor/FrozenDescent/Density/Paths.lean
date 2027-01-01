/- Adapted from Level.Descent.Density.Paths by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Cross

/-! A crossing sum has to come from an admissible source. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical

variable {F : ℕ → Prop} {A : ℝ} {x t : ℕ}

theorem absent_right (hf : Stable F) (hx : ¬RightEvent x) (ht : t + 1 < 2400000) :
    flow F t 0 x ≤ 0 := by
  rw [flow_origin hf]
  split
  · next h =>
    have h1 : oddCount x (t + 1) ≤ 117000 := by
      have := h.1.2
      rw [odd_next]
      omega
    have hs : scale ≤ advance x (t + 1) :=
      le_of_not_gt fun hu => hx ⟨t + 1, ht, h1, hu⟩
    have hh : mark (advance x (t + 1)) = 1 := ite_eq_left hs
    rw [hh]
    exact mul_nonpos_of_nonneg_of_nonpos (discount_nonneg ..) (sub_nonpos.mpr (mark_cap _))
  · exact le_rfl

theorem one_path (hf : Stable F) (hx : Odd x) :
    ∑ t ∈ range 2340000, flow F (t + 1) 0 x ≤
      if Source F x then 1 / (x : ℝ) else 0 := by
  by_cases hv : RightEvent x
  · by_cases ha : F x
    · simpa only [Source, hx, ha, hv, true_and, and_true] using pay_all hf ha hx.pos 2340000
    · rw [ite_eq_right (show ¬ Source F x from fun h => ha h.2.1)]
      exact le_of_eq (sum_eq_zero fun t _ => by simp only [flow_origin hf,ha,and_false,
        ite_false])
  · rw [ite_eq_right (show ¬ Source F x from fun h => hv h.2.2.2)]
    exact sum_nonpos fun t ht => absent_right hf hv (by have := mem_range.mp ht; omega)

theorem pay_sources (hf : Stable F) (budget : BandCost F A) (S : Finset ℕ)
    (hS : ∀ x ∈ S, Odd x ∧ x < 2 ^ 2600000) :
    ∑ t ∈ range 2340000, ∑ x ∈ S, flow F (t + 1) 0 x ≤ A + 0.063 := by
  rw [sum_comm]
  apply le_trans (sum_le_sum fun x hx => one_path hf (hS x hx).1)
  rw [← sum_filter]
  apply source_cost budget
  intro x hx
  exact ⟨(hS x (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩

end CollatzLocal.Descent
end
