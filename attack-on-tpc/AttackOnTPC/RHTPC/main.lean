import AttackOnTPC.RHTPC.Spine.ExplicitMargin
import AttackOnTPC.RHTPC.Spine.Moments
import AttackOnTPC.RHTPC.Spine.Forward
import AttackOnTPC.RHTPC.Spine.Reverse

/-!
# RH and ordinary twin primes, conditional on the mixed sieve inequality

The sole conjecture is CX_RH_TPC_MIXED_SIEVE. The four analytic lemmas in
AnalyticEstimates still need proof in Lean. ConditionalClosure is the target
type after these lemmas have been provided.
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

theorem rh_iff_tpc (est : AnalyticEstimates) (cx : CX_RH_TPC_MIXED_SIEVE) :
    _root_.RiemannHypothesis ↔ AttackOnTPC.TwinPrimeConjecture :=
  ⟨tpc_of_rh est.margin est.coefficient est.progressions cx, rh_of_tpc est.growth cx⟩

theorem conditionalClosure_of_estimates (est : AnalyticEstimates) : ConditionalClosure :=
  rh_iff_tpc est

theorem rh_iff_gp_tail_floor (est : AnalyticEstimates) (cx : CX_RH_TPC_MIXED_SIEVE) :
    _root_.RiemannHypothesis ↔ AttackOnTPC.GPTailFloor :=
  (rh_iff_tpc est cx).trans AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR

/-- A more explicit route discharging the two transfer estimates from
    an explicit-formula margin and the localized moment inequality. -/
theorem conditionalClosure_of_bounds (hp : ExplicitMargin) (hz : LocalizedMoments)
    (hc : MobiusMain) (ha : MeanAP) : ConditionalClosure :=
  conditionalClosure_of_estimates
    ⟨margin_of_explicit hp, growth_of_localized hz, hc, ha⟩

end AttackOnTPC.RHTPC
