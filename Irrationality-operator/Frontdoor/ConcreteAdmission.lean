import Frontdoor.ConcreteSystem
import Frontdoor.CubicGrowthEdge
import Frontdoor.WeightAdmissionEdge

/-!
# Admission of the actual clipped cubic system

Every field of the generic input's admission record is supplied by a proof
about the fixed FRONTDOOR definitions. This module adds no project axiom.
Static source candidate; native verification is pending.
-/

namespace NumberTheory.Frontdoor

theorem cubicSystem_admitted (b : ℕ) (hb : 2 ≤ b) (s : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1) : General.Admitted (cubicSystem b s) := by
  refine {
    q_positive := denom_positive b
    step := denom_step b
    weights_ge_four := ?_
    weights_mono := weight_monotone b s hs ht
    weights_unbounded := weights_unbounded_of_cutoff b s (cubic_cutoff b hb)
    ratio_admits := twice_weight_le_ratio b s
  }
  intro n
  exact weight_ge_four_of_cutoff b s n (cubic_cutoff b hb n)

end NumberTheory.Frontdoor
