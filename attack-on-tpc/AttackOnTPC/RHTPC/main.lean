import AttackOnTPC.RHTPC.Spine.MellinRates
import AttackOnTPC.RHTPC.Spine.MellinCoefficients
import AttackOnTPC.RHTPC.Spine.SignedAbel
import AttackOnTPC.RHTPC.Spine.PacketCutoff
import AttackOnTPC.RHTPC.Spine.HadamardMass
import AttackOnTPC.RHTPC.Spine.EulerSlope
import AttackOnTPC.RHTPC.Spine.OddEuler
import AttackOnTPC.RHTPC.Spine.AbelBoundary
import AttackOnTPC.RHTPC.Spine.DeficitGrowth
import AttackOnTPC.RHTPC.Spine.DyadicSlope
import AttackOnTPC.RHTPC.Spine.ZetaEuler
import AttackOnTPC.RHTPC.Spine.EulerCompare
import AttackOnTPC.RHTPC.Spine.IntegratedZeros
import AttackOnTPC.RHTPC.Spine.AbelCoefficient
import AttackOnTPC.RHTPC.Spine.AbelWeights
import AttackOnTPC.RHTPC.Spine.EulerLower
import AttackOnTPC.RHTPC.Spine.RowLimit
import AttackOnTPC.RHTPC.Spine.IntegratedMargin
import AttackOnTPC.RHTPC.Spine.AbelGap
import AttackOnTPC.RHTPC.Spine.DiscreteMargin
import AttackOnTPC.RHTPC.Spine.ForwardGap
import AttackOnTPC.RHTPC.Spine.DeficitTest
import AttackOnTPC.RHTPC.Spine.ExplicitMargin
import AttackOnTPC.RHTPC.Spine.Moments
import AttackOnTPC.RHTPC.Spine.Forward
import AttackOnTPC.RHTPC.Spine.Reverse

/-!
# RH and ordinary twin primes, conditional on the mixed sieve inequality

The arithmetic input is CX_RH_TPC_MIXED_SIEVE. The receivers below
give sufficient analytic estimates. The final two use geometric growth rates
for the full Mellin coefficients. Each still takes four analytic
parameters, all open proof obligations.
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

/-- A separate route using one signed cofinal estimate, the integrated
    prime discrepancy and a single unweighted deficit test. -/
theorem conditionalClosure_of_discrete (hp : DiscreteMargin) (hz : DeficitTest)
    (hs : SmallMainGap) : ConditionalClosure := by
  intro cx
  exact ⟨tpc_of_gap (margin_of_explicit (explicitMargin_of_discrete hp)) hs cx,
    rh_of_deficit hz cx⟩

/-- A single integrated estimate supplies the main term and the squares.
    The signed small-divisor bound is needed only on finite Abel windows. -/
theorem conditionalClosure_of_windows (hp : IntegratedEstimate) (hz : DeficitTest)
    (hw : AbelWindows) : ConditionalClosure :=
  conditionalClosure_of_discrete (discreteMargin_of_integrated hp) hz
    (smallMainGap_of_windows hw)

/-- Classical analytic statements and a coefficient bound are explicit
    parameters. No use of an independent RH theorem is made. -/
theorem conditionalClosure_of_zero_and_row_estimates
    (hf : IntegratedExplicitFormula) (hm : ZeroMassBound)
    (hz : DeficitRatio) (hb : CubeBV) : ConditionalClosure :=
  conditionalClosure_of_windows (integratedEstimate_of_zeros hf hm)
    (deficitTest_of_ratio hz) (abelWindows_of_cubeBV hb)

theorem conditionalClosure_of_classical_inputs
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hz : DeficitRatio) (hb : CubeBV) : ConditionalClosure :=
  conditionalClosure_of_zero_and_row_estimates hf (zeroMassBound_of_hadamard hm) hz hb

theorem conditionalClosure_of_mellin_gap
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hg : MellinPacketGap) (hb : CubeBV) : ConditionalClosure :=
  conditionalClosure_of_classical_inputs hf hm (deficitRatio_of_packetGap hg) hb

/-- A one-sided test of the signed progression error suffices. -/
theorem conditionalClosure_of_signed_tests
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hg : MellinPacketGap) (he : SignedAbelTest) : ConditionalClosure :=
  conditionalClosure_of_windows (integratedEstimate_of_hadamard hf hm)
    (deficitTest_of_packetGap hg) (abelWindows_of_signed he)

theorem conditionalClosure_of_coefficients
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hc : MellinCoefficients) (he : SignedAbelTest) : ConditionalClosure :=
  conditionalClosure_of_signed_tests hf hm (packetGap_of_coefficients hc) he

theorem conditionalClosure_of_rates
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hr : MellinRates) (he : SignedAbelTest) : ConditionalClosure :=
  conditionalClosure_of_coefficients hf hm (coefficients_of_rates hr) he

theorem conditionalClosure_of_rates_and_cubeBV
    (hf : IntegratedExplicitFormula) (hm : HadamardMassIdentity)
    (hr : MellinRates) (hb : CubeBV) : ConditionalClosure :=
  conditionalClosure_of_rates hf hm hr (signedAbelTest_of_cubeBV hb)

end AttackOnTPC.RHTPC

#print axioms AttackOnTPC.RHTPC.eventualSlope
#print axioms AttackOnTPC.RHTPC.hadamard_mass_lt
#print axioms AttackOnTPC.RHTPC.conditionalClosure_of_coefficients

#print axioms AttackOnTPC.RHTPC.conditionalClosure_of_rates
#print axioms AttackOnTPC.RHTPC.conditionalClosure_of_rates_and_cubeBV
