import RoyalCourtFullChoice.Spine.Definitions

/-! Pass between all inhabited subsets of one type and an indexed family of subsets. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

theorem indexed_iff_fullGraphChoice :
    IndexedGraphChoice.{u} ↔ FullGraphChoice.{u} := by
  constructor
  · intro ac X
    let I := {A : Part X // ∃ x, A x}
    obtain ⟨G, gm, ge, gu⟩ :=
      ac I X (fun i => i.val) (fun i => i.property)
    let C : Selector X := fun A x =>
      ∃ h : (∃ t, A t), G ⟨A, h⟩ x
    refine ⟨C, ?_, ?_, ?_⟩
    · intro A x hx
      obtain ⟨h, hg⟩ := hx
      exact gm ⟨A, h⟩ x hg
    · intro A h
      obtain ⟨x, hx⟩ := ge ⟨A, h⟩
      exact ⟨x, h, hx⟩
    · intro A x y hx hy
      obtain ⟨h, gx⟩ := hx
      obtain ⟨_hOther, gy⟩ := hy
      -- Proof irrelevance identifies the two proofs that A is inhabited.
      exact gu ⟨A, h⟩ x y gx gy
  · intro ac I X A hA
    obtain ⟨C, hm, he, hu⟩ := ac X
    exact ⟨fun i => C (A i), fun i => hm (A i),
      fun i => he (A i) (hA i), fun i => hu (A i)⟩

end RoyalCourt.FullChoice
