/- Adapted from Level.Descent.Density.Physical by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Traffic

/-! A finite-interval input to the density argument. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {S E : Finset ℕ}

theorem finite_bridge
    (h : ∀ x ∈ S, Odd x ∧ 2 ^ 218000 ≤ x ∧ x < 2 ^ 238000 ∧
      (∀ i, 128 ≤ advance x i) ∧
      (∀ i < 2230000, advance x i < 2 ^ 640 → Steep 27 43 (advance x i) → advance x i ∈ E)) :
    harm S ≤ 9.146345 + 1097561400000 * harm E := by
  classical
  choose! f hf using
    (show ∀ x ∈ S, ∃ z, Cut x z from fun x hx =>
      find_cut (h x hx).1 (h x hx).2.1 (h x hx).2.2.1 (h x hx).2.2.2.1)
  let A := fun x => 2 ^ 640 ≤ f x
  let V := S.filter fun x => ¬A x
  have low (x : ℕ) (hx : x ∈ V) : 128 ≤ f x ∧ f x < 2 ^ 640 ∧ f x ∈ E := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hx
    have hs : f x < 2 ^ 640 := lt_of_not_ge hn
    obtain ⟨hpos,ho,t,ht,he,_⟩ := hf x hm
    refine ⟨hpos,hs,?_⟩
    have hr : Steep 27 43 (f x) := by
      rcases ho with h1|h2|h3
      · exact False.elim ((not_lt_of_ge
          ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 640 ≤ 21000)).trans h1.1)) hs)
      · exact False.elim ((not_lt_of_ge
          ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 640 ≤ 2100)).trans h2.1)) hs)
      · exact h3
    rw [← he] at hs hr ⊢
    exact (h x hm).2.2.2.2 _ ht hs hr
  have sub : V.image f ⊆ E := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (low x hx).2.2
  have ra (z : ℕ) (hz : z ∈ V.image f) : 128 ≤ z ∧ rate z = 39 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact ⟨(low x hx).1, ite_eq_right (not_le.mpr (low x hx).2.1)⟩
  rw [harm_parts S A]
  apply add_le_add
  · exact lump_high f fun _ hx => ⟨(mem_filter.mp hx).2, hf _ (mem_filter.mp hx).1⟩
  · refine (lump f ra (S := V) fun x hx =>
      ⟨mem_image_of_mem _ hx, hf _ (mem_filter.mp hx).1⟩).trans ?_
    have := harm_sub sub
    linarith

theorem physical
    (h : ∀ x ∈ S, Odd x ∧ 2 ^ 218000 ≤ x ∧ x < 2 ^ 238000 ∧
      ∀ i, 2 ^ 640 ≤ advance x i) :
    harm S ≤ 9.146345 := by
  have hc : ∀ x ∈ S, ∃ z, 2 ^ 640 ≤ z ∧ Cut x z := by
    intro x hx
    obtain ⟨ho,hp,hu,hl⟩ := h x hx
    obtain ⟨z,hz⟩ := find_cut ho hp hu fun i =>
      (show 128 ≤ 2 ^ 640 by decide +kernel).trans (hl i)
    obtain ⟨t,_,he,_⟩ := hz.2.2
    exact ⟨z,he ▸ hl t,hz⟩
  choose! f hf using hc
  exact lump_high f hf

end CollatzLocal.Descent
end
