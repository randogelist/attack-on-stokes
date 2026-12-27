import RoyalCourtFullChoice.Spine.Coloring

/-! The first point condition implies strict totality and transitivity, including on infinite carriers. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

variable {X : Type u}

theorem first_strict {r : X → X → Prop} (h : FirstOnAll r) :
    StrictOrderWithMinima r := by
  refine ⟨?_, ?_, ?_, h⟩
  · intro x
    obtain ⟨i, hi, hn, _⟩ := h (fun t => t = x) ⟨x, rfl⟩
    change i = x at hi
    subst i
    exact hn x rfl
  · intro x y z hxy hyz
    obtain ⟨i, hi, hn, ho⟩ :=
      h (fun t => t = x ∨ t = y ∨ t = z) ⟨x, Or.inl rfl⟩
    rcases hi with e | e | e
    · subst i
      apply ho z (Or.inr (Or.inr rfl))
      intro exz
      have hyx : r y x := exz.symm ▸ hyz
      exact hn y (Or.inr (Or.inl rfl)) hyx
    · subst i
      exact False.elim (hn x (Or.inl rfl) hxy)
    · subst i
      exact False.elim (hn y (Or.inr (Or.inl rfl)) hyz)
  · intro x y ne
    obtain ⟨i, hi, _, ho⟩ := h (fun t => t = x ∨ t = y) ⟨x, Or.inl rfl⟩
    rcases hi with e | e
    · subst i
      exact Or.inl (ho y (Or.inr rfl) ne)
    · subst i
      exact Or.inr (ho x (Or.inl rfl) (fun eyx => ne eyx.symm))

theorem coloring_strict {red : Coloring X} (h : Valid red) :
    StrictOrderWithMinima (edge red) :=
  first_strict (coloring_first h)

theorem court_iff_order : CourtColoring.{u} ↔ CourtWellOrdering.{u} := by
  constructor
  · intro h X
    obtain ⟨red, hr⟩ := h X
    exact ⟨edge red, coloring_strict hr⟩
  · intro h X
    obtain ⟨r, hr⟩ := h X
    exact ⟨earlierPositive r, first_coloring hr.2.2.2⟩

end RoyalCourt.FullChoice
