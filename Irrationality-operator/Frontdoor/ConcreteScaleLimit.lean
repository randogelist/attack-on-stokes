import Frontdoor.CubicLogErrorEdge
import Frontdoor.RoundingErrorEdge
import Frontdoor.ScaleLimitEdge

/-!
# The actual FRONTDOOR cylinder quantity has a finite positive limit

The three concrete summability proofs discharge every error premise in the
generic scale-limit edge. The theorem below uses neither project research
axiom. Native verification of this new source remains pending.
-/

open Filter
open scoped Topology

namespace NumberTheory.Frontdoor

theorem concrete_scale_product_limit (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 < s) (ht : s < 1) :
    Tendsto (fun n : ℕ => (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
        atTop (nhds (Real.exp (countLogConstant b s + s * Real.log 2))) ∧
      0 < Real.exp (countLogConstant b s + s * Real.log 2) := by
  exact scale_product_tendsto_positive_of_summable_errors b hb s hs.le
    (summable_cubicLogError b hb)
    (summable_weightLogError b hb s hs ht)
    (summable_digitLogError b hb s hs ht)

end NumberTheory.Frontdoor
