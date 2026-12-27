import OldroydBConcentration.Spine.Support

namespace OldroydBConcentration
open Finset
open scoped Classical

/-- The active step is strictly below all 29 distinct progression terms. -/
theorem support_card_of_progression {N : ℕ} {x : ℕ → ℝ}
    (h : ∃ n a : ℕ, 0 < n ∧ n ≤ N ∧ 0 < x n ∧ 6*n < a ∧
      (∀ k < 29, 0 < x (a+k*n)) ∧ 34*n < a+28*n ∧ a+28*n ≤ N) :
    30 ≤ ((Icc 1 N).filter (fun i => x i ≠ 0)).card := by
  obtain ⟨n, a, hn, hnN, hxn, ha, hx, _, hlast⟩ := h
  let f : ℕ → ℕ := fun k => a + k*n
  have hf : Function.Injective f := by
    intro i j he
    change a + i*n = a + j*n at he
    exact mul_right_cancel₀ hn.ne' (Nat.add_left_cancel he)
  have hsep : n ∉ (range 29).image f := by
    intro hm
    obtain ⟨k, _, he⟩ := mem_image.mp hm
    change a + k*n = n at he
    omega
  calc
    30 = (insert n ((range 29).image f)).card := by
      rw [card_insert_of_notMem hsep, card_image_of_injective _ hf, card_range]
    _ ≤ _ := by
      apply card_le_card
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hnN⟩, hxn.ne'⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      have hk' := mem_range.mp hk
      have hmul := Nat.mul_le_mul_right n (show k ≤ 28 by omega)
      refine mem_filter.mpr ⟨mem_Icc.mpr ?_, (hx k hk').ne'⟩
      change 1 ≤ a + k*n ∧ a + k*n ≤ N
      omega

end OldroydBConcentration
