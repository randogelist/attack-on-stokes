import Frontdoor.CubicGrowthEdge
import Frontdoor.AlphabetEdge

/-! AX05.1: specialize the parent all-index alphabet and weight bounds.
Initial source candidate; no native elaboration has been performed. -/

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

/-- The actual maximal digit sequence is admissible at every index. -/
theorem ax05_maximal_code_admissible (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) :
    Admissible b σ (alphabet b σ) := by
  intro n
  exact ⟨(by decide : (1 : ℕ) ≤ 2).trans
    (alphabet_ge_two_of_cutoff b σ n (cubic_cutoff b hb n)), le_rfl⟩

/-- The clipped weight has a positive denominator at every index. -/
theorem ax05_weight_pos (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (n : ℕ) :
    0 < weight b σ n :=
  weight_pos_of_cutoff b σ n (cubic_cutoff b hb n)

end NumberTheory.FrontdoorSpecialisation2
