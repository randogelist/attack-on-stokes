import RoyalCourtChoice.Spine.Codes
import RoyalCourtChoice.Spine.Products

/-!
Royal Court and the Axiom of Choice. The main endpoint uses total,
single-valued graphs, the set-theoretic definition of a function.
The two universe parameters are independent.
-/

namespace RoyalCourtChoice
set_option autoImplicit false
universe u v

/-- For each given family, a single coloring is equivalent to a selection
graph for that same family. No nonemptiness hypothesis is needed here. -/
theorem ROYAL_COURT_FAMILY_IFF {L : Type u} (I : L → Type v) :
    RCFor I ↔ HasGraph I :=
  ⟨graph_of_real, real_of_graph⟩

theorem ROYAL_COURT_TO_AC (h : RoyalCourt.{u,v}) : GraphAC.{u,v} :=
  fun L I hn => graph_of_real (h L I hn)

theorem AC_TO_ROYAL_COURT (h : GraphAC.{u,v}) : RoyalCourt.{u,v} :=
  fun L I hn => real_of_graph (h L I hn)

/-- One continuous coloring of the disjoint union for every family. -/
theorem ROYAL_COURT_IFF_AC : RoyalCourt.{u,v} ↔ GraphAC.{u,v} :=
  ⟨ROYAL_COURT_TO_AC, AC_TO_ROYAL_COURT⟩

/-- The two formulations agree at the level of existence for each family. -/
theorem REAL_IFF_DIGITS {L : Type u} (I : L → Type v) :
    RCFor I ↔ DigitFamily I :=
  (ROYAL_COURT_FAMILY_IFF I).trans (digits_iff_graph Classical.em I).symm

/-- Optional typed function formulation. The graph endpoint above does
not take the extra graph-to-data operation as an argument. -/
theorem ROYAL_COURT_IFF_FUNCTION_AC (assemble : UniqueAssembly.{u,v}) :
    RoyalCourt.{u,v} ↔ FunctionAC.{u,v} :=
  ROYAL_COURT_IFF_AC.trans (graph_iff_function_ac assemble)

end RoyalCourtChoice
