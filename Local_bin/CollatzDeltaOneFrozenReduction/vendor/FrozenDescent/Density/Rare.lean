/- Adapted from Level.Descent.Density.Rare by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Harm

/-! The last cut is either rare or below the ceiling. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset

theorem shape_price {S : Finset ℕ} (h : ∀ z ∈ S, 2 ^ 640 ≤ z ∧ Shape z) :
    harm S ≤ 13 / 10 ^ 12 := by
  classical
  let A := fun z => 2 ^ 21000 ≤ z ∧ Steep 8 15 z
  let B := fun z => 2 ^ 2100 ≤ z ∧ Steep 3 5 z
  have ha : harm (S.filter A) ≤ 1 / 10 ^ 15 :=
    above_weight far_bound fun _ hx => (mem_filter.mp hx).2
  let U := S.filter (fun z => ¬A z)
  have hb : harm (U.filter B) ≤ 1 / 10 ^ 15 :=
    above_weight middle_bound fun _ hx => (mem_filter.mp hx).2
  have hc : harm (U.filter (fun z => ¬B z)) ≤ 1298 / 10 ^ 14 := by
    refine above_weight near_bound ?_
    intro z hz
    obtain ⟨hu, hn⟩ := mem_filter.mp hz
    obtain ⟨hs, hm⟩ := mem_filter.mp hu
    obtain ⟨hl,hp⟩ := h _ hs
    exact ⟨hl, (hp.resolve_left hm).resolve_left hn⟩
  have hf : harm S = harm (S.filter A) + harm U := harm_parts S A
  rw [hf, harm_parts U B]
  linarith

theorem parity_size {S : Finset ℕ} {a b : ℕ} (h : ∀ x ∈ S, Odd x ∧ a ≤ x ∧ x ≤ b)
    (hab : a ≤ b) (ha : Odd a) (hb : Odd b) : 2 * S.card + a ≤ b + 2 := by
  have hc : S.card ≤ (Icc (a / 2) (b / 2)).card := by
    refine card_le_card_of_injOn (fun x => x / 2) ?_ ?_
    · intro x hx
      obtain ⟨_,hl,hu⟩ := h x hx
      exact mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩
    · intro x hx y hy he
      have := Nat.odd_iff.mp (h x hx).1
      have := Nat.odd_iff.mp (h y hy).1
      dsimp at he
      omega
  rw [Nat.card_Icc] at hc
  rw [Nat.odd_iff] at ha hb
  omega

end CollatzLocal.Descent
end
