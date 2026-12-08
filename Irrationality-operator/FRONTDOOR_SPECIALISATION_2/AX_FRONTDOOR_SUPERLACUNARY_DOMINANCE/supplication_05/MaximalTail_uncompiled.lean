import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.supplication_01.MaximalCode_uncompiled
import Frontdoor.VariableTailEdge

/-! AX05.5: reuse the parent all-index tail bound, at the exact
first omitted digit j+1. Initial source candidate; native elaboration pending. -/

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

/-- Keep the parent's original constant 2 and the exact shift. -/
theorem ax05_maximal_tail_bound
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1)
    (j : ℕ) :
    variableTail b (alphabet b σ) (j + 1) ≤
      2 / ((denom b (j + 1) : ℝ) * (weight b σ (j + 1) : ℝ)) := by
  have h := (variableTail_bounds b hb σ hs.le ht.le
    (alphabet b σ) (ax05_maximal_code_admissible b hb σ) (j + 1)).2
  simpa only [mul_comm] using h

end NumberTheory.FrontdoorSpecialisation2
