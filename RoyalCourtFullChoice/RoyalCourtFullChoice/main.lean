import RoyalCourtFullChoice.Spine.Bridges
import RoyalCourtFullChoice.Spine.Correspondence

/-! Public statements of the Royal Court equivalences. The propositions have no added logic parameters. -/

set_option autoImplicit false

namespace RoyalCourt.FullChoice

universe u

/-- Indexed choice as a graph on the family and its common ambient type. -/
theorem indexedChoice_iff_courtColoring :
    IndexedGraphChoice.{u} ↔ CourtColoring.{u} :=
  ⟨indexed_to_court, court_to_indexed⟩

/-- Only legal, nonempty, disjoint signed words can receive the red label. -/
theorem indexedChoice_iff_signedCourtColoring :
    IndexedGraphChoice.{u} ↔ SignedCourtColoring.{u} :=
  indexedChoice_iff_courtColoring.trans court_iff_signed

/-- Every inhabited subset has a first element in a strict total order. -/
theorem indexedChoice_iff_wellOrdering :
    IndexedGraphChoice.{u} ↔ CourtWellOrdering.{u} :=
  indexedChoice_iff_courtColoring.trans court_iff_order

/-- On one carrier the two formulas are inverse on their respective domains. -/
theorem signedOrderCorrespondence (X : Type u) :
    (∀ red : Coloring X, ExactColoring red →
      StrictOrderWithMinima (edge red) ∧ signFromOrder (edge red) = red) ∧
    (∀ r : X → X → Prop, StrictOrderWithMinima r →
      ExactColoring (signFromOrder r) ∧ edge (signFromOrder r) = r) :=
  ⟨fun _ h => ⟨coloring_strict h.1, signFromOrder_edge h⟩,
   fun _ h => ⟨signFromOrder_exact h, edge_signFromOrder h⟩⟩

end RoyalCourt.FullChoice
