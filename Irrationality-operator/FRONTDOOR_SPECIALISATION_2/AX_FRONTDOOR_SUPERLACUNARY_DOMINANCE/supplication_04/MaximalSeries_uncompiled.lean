import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_01.MaximalCode_uncompiled
import Frontdoor.VariableTailEdge

/-! AX05.4: reuse the parent admissible series theorem.
Initial source candidate; native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

/-- The maximal digit stream is one actual parent variable series. -/
theorem ax05_maximal_series_summable (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) :
    Summable (variableTerm b (alphabet b σ)) :=
  variable_series_summable b hb σ (alphabet b σ)
    (ax05_maximal_code_admissible b hb σ)

end NumberTheory.FrontdoorSpecialisation2
