import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Basic

open Set Filter Topology

namespace NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation

theorem analytic_zeroSet_countable {U : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hU : IsConnected U)
    {x : ℂ} (hx : x ∈ U) (hn : g x ≠ 0) :
    ({z | g z = 0} ∩ U).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (isDiscrete_of_codiscreteWithin _)
  simpa using! hg.preimage_zero_mem_codiscreteWithin hn hx hU

end NumberTheory.FrontdoorSpecialisation2.AnalyticFoundation
