import Frontdoor.ProjectAssembly
import Frontdoor.ConcreteScaleBalance

/-!
# FRONTDOOR closure relative to the two authorized project inputs

The actual scale-balance argument now supplies the last concrete hypothesis
of `frontdoor_of_project_inputs`. The endpoint below has only the base
parameter and its admission condition as explicit arguments.

It remains relative to `AX_GENERAL_WITNESSED_FRONTIER_CORE` and
`AX_FRONTIER_CRITICAL_MEASURE`. Neither research input has been replaced by
a checked proof in this module. This is a soft-A source candidate, not an
assertion of native closure, final certification, or database admission.
-/

namespace NumberTheory.Frontdoor

theorem frontdoor_of_project_axioms (b : ℕ) (hb : 2 ≤ b) : Statement b := by
  exact frontdoor_of_project_inputs b hb
    (fun s hs ht => concrete_critical_balance b hb s hs ht)

end NumberTheory.Frontdoor
