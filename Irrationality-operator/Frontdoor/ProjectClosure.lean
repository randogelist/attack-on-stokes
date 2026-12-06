import Frontdoor.ProjectAssembly
import Frontdoor.ConcreteScaleBalance

/-!
# FRONTDOOR public closure

The historical endpoint name is preserved, but its proof now uses the
native endpoint. Neither declared project research axiom is invoked.
Matching native compilation and the remote theorem-level axiom inspection
remain required before reporting closure.
-/

namespace NumberTheory.Frontdoor

theorem frontdoor_of_project_axioms (b : ℕ) (hb : 2 ≤ b) : Statement b := by
  exact frontdoor_native b hb

end NumberTheory.Frontdoor
