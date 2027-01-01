-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Times.Limit

/-! Removing a density-zero exception on each fixed arithmetic progression. -/

@[expose] public section
namespace CollatzLocal.Pace
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open Filter Topology

variable {u r : ℕ} {F P R : ℕ → Prop} {p : ℝ}

theorem difference (hr : r < u) (h : ∀ x, R x → F x → P x)
    (n : ℕ) (hn : 0 < n) :
    proportion (fun i => F (u * i + r)) n - proportion (fun i => P (u * i + r)) n ≤
      u * (1 - proportion R (u * n)) := by
  classical
  let A := (range n).filter fun i => F (u * i + r)
  let B := (range n).filter fun i => P (u * i + r)
  let E := (range n).filter fun i => ¬R (u * i + r)
  have hu : 0 < u := by omega
  have h1 : A ⊆ B ∪ E := by
    intro i hi
    obtain ⟨hi, hf⟩ := mem_filter.mp hi
    by_cases ht : R (u * i + r)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, h _ ht hf⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi, ht⟩)
  have h2 : E.card ≤ #{x ∈ range (u * n) | ¬R x} := by
    refine card_le_card_of_injOn (fun i => u * i + r) ?_ ?_
    · intro i hi
      obtain ⟨hi, hp⟩ := mem_filter.mp hi
      have le := Nat.mul_le_mul_left u (show i + 1 ≤ n from mem_range.mp hi)
      rw [Nat.mul_succ] at le
      exact mem_filter.mpr ⟨mem_range.mpr (show u * i + r < u * n by omega), hp⟩
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel he)
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_filter_add_card_filter_not (s := range (u * n)) (fun x => R x)
  rw [card_range] at h4
  have h5 : A.card + #{x ∈ range (u * n) | R x} ≤ B.card + u * n := by omega
  have h6 : (A.card : ℝ) + (#{x ∈ range (u * n) | R x} : ℝ) ≤ B.card + (u : ℝ) * n := by
    exact_mod_cast h5
  change (A.card : ℝ) / n - (B.card : ℝ) / n ≤ _
  rw [proportion, Nat.cast_mul]
  field_simp
  linarith only [h6]

theorem transfer (hr : r < u) (ht : Tendsto (proportion R) atTop (𝓝 1))
    (hf : Tendsto (proportion (fun i => F (u * i + r))) atTop (𝓝 p))
    (h : ∀ x, R x → (F x ↔ P x)) :
    Tendsto (proportion (fun i => P (u * i + r))) atTop (𝓝 p) := by
  have hu : 0 < u := by omega
  have hm : Tendsto (fun n => u * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hu) tendsto_id
  have he : Tendsto (fun n => (u : ℝ) * (1 - proportion R (u * n))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht.comp hm)).const_mul (u : ℝ)
  have l := hf.sub he
  have v := hf.add he
  rw [sub_zero] at l
  rw [add_zero] at v
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l v ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact sub_le_comm.mp (difference hr (fun x hx => (h x hx).mp) n hn)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact sub_le_iff_le_add'.mp (difference hr (fun x hx => (h x hx).mpr) n hn)

end CollatzLocal.Pace
end
