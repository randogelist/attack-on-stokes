import RoyalCourtFullChoice.Spine.Coloring

/-! Derive excluded middle separately from each global premise. This step never uses first_selector. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

/-- The two subsets coincide when p holds. Uniqueness then identifies their selected elements. -/
theorem selector_em {C : Selector X} (h : Selects C)
    (a b : X) (hab : a ≠ b) : ∀ p : Prop, p ∨ ¬ p := by
  intro p
  let U : Part X := fun x => x = a ∨ p
  let V : Part X := fun x => x = b ∨ p
  obtain ⟨x, cx⟩ := h.2.1 U ⟨a, Or.inl rfl⟩
  obtain ⟨y, cy⟩ := h.2.1 V ⟨b, Or.inl rfl⟩
  rcases h.1 U x cx with ex | hp
  · rcases h.1 V y cy with ey | hp
    · right
      intro hp
      have e : U = V := by
        funext t
        exact propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
      have vx : C V x := e ▸ cx
      exact hab ((ex.symm.trans (h.2.2 V x y vx cy)).trans ey)
    · exact Or.inl hp
  · exact Or.inl hp

/-- At the two different first points, p would produce incompatible directions. -/
theorem first_em {r : X → X → Prop} (h : FirstOnAll r)
    (a b : X) (hab : a ≠ b) : ∀ p : Prop, p ∨ ¬ p := by
  intro p
  let U : Part X := fun x => x = a ∨ p
  let V : Part X := fun x => x = b ∨ p
  obtain ⟨x, hx, _, hout⟩ := h U ⟨a, Or.inl rfl⟩
  obtain ⟨y, hy, hno, _⟩ := h V ⟨b, Or.inl rfl⟩
  rcases hx with ex | hp
  · rcases hy with ey | hp
    · right
      intro hp
      have ne : x ≠ y := fun e => hab ((ex.symm.trans e).trans ey)
      exact hno x (Or.inr hp) (hout y (Or.inr hp) ne)
    · exact Or.inl hp
  · exact Or.inl hp

theorem two_points : ∃ a b : ULift.{u} Bool, a ≠ b := by
  refine ⟨⟨false⟩, ⟨true⟩, ?_⟩
  intro e
  have bad : false = true := congrArg (fun t : ULift.{u} Bool => t.down) e
  cases bad

theorem graph_excluded_middle (h : FullGraphChoice.{u}) :
    ∀ p : Prop, p ∨ ¬ p := by
  obtain ⟨C, hc⟩ := h (ULift.{u} Bool)
  obtain ⟨a, b, ne⟩ := two_points.{u}
  exact selector_em hc a b ne

theorem court_excluded_middle (h : CourtColoring.{u}) :
    ∀ p : Prop, p ∨ ¬ p := by
  obtain ⟨red, hr⟩ := h (ULift.{u} Bool)
  obtain ⟨a, b, ne⟩ := two_points.{u}
  exact first_em (coloring_first hr) a b ne

end RoyalCourt.FullChoice
