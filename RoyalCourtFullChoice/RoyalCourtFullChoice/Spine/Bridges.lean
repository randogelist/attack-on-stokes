import RoyalCourtFullChoice.Spine.Indexed
import RoyalCourtFullChoice.Spine.Logic
import RoyalCourtFullChoice.Spine.Tower

/-! The fixed-type bridge uses explicit propositional excluded middle. Each global implication obtains it from its own premise. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

theorem selector_iff_coloring (em : ∀ p : Prop, p ∨ ¬ p) (X : Type u) :
    (∃ C : Selector X, Selects C) ↔ (∃ red : Coloring X, Valid red) := by
  constructor
  · intro h
    obtain ⟨C, hc⟩ := h
    exact ⟨earlierPositive (beforeCut C), first_coloring (selector_first em hc)⟩
  · intro h
    obtain ⟨red, hr⟩ := h
    exact ⟨minimalGraph (edge red), first_selector em (coloring_first hr)⟩

theorem fullChoice_iff_courtColoring (em : ∀ p : Prop, p ∨ ¬ p) :
    FullGraphChoice.{u} ↔ CourtColoring.{u} := by
  constructor
  · exact fun h X => (selector_iff_coloring em X).mp (h X)
  · exact fun h X => (selector_iff_coloring em X).mpr (h X)

theorem indexedChoice_iff_courtColoring_with_em (em : ∀ p : Prop, p ∨ ¬ p) :
    IndexedGraphChoice.{u} ↔ CourtColoring.{u} :=
  indexed_iff_fullGraphChoice.trans (fullChoice_iff_courtColoring em)

theorem indexed_to_court (h : IndexedGraphChoice.{u}) : CourtColoring.{u} := by
  have full : FullGraphChoice.{u} := indexed_iff_fullGraphChoice.mp h
  exact (fullChoice_iff_courtColoring (graph_excluded_middle full)).mp full

theorem court_to_indexed (h : CourtColoring.{u}) : IndexedGraphChoice.{u} := by
  have full : FullGraphChoice.{u} :=
    (fullChoice_iff_courtColoring (court_excluded_middle h)).mpr h
  exact indexed_iff_fullGraphChoice.mpr full

end RoyalCourt.FullChoice
