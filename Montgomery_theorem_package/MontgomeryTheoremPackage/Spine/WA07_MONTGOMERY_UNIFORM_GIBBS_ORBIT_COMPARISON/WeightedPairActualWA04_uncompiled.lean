import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.WeightedPairToFlexible_uncompiled
import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.UpperFlexibleReceiver_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/--
Direct actual-zeta WA04 receiver from the weighted pair-complexity donor.

The only arithmetic research input here is the weighted pair-complexity
logarithmic saving. The RH pair-correlation square-mass law is theorem-port
support under the already-fixed RH hypothesis.
-/
theorem weightedPairComplexity_to_actual_WA04
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hSqRH : CriticalHighShellRHPairCorrelationSquareMassLaw)
    (hRepro : FlexibleFourthLocalReproductionPort)
    (hTerminal : FlexibleFourthSupToActualTailPort hRH)
    (hPair : CriticalHighShellWeightedPairComplexityRHLogSaving) :
    WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.Holds
      actualPrimeCountingProfile := by
  have hSq : CriticalHighShellSquareMassLaw :=
    rhPairCorrelationSquareMass_to_squareMass hSqRH
  have hFlexible : CriticalHighShellCenteredPairSumFlexibleLaw :=
    weightedPairComplexityRHLogSaving_to_flexiblePairSum hSqRH hPair
  exact pairSumFlexible_to_actual_WA04
    hRH Z hSq hRepro hTerminal hFlexible

/-- Direct actual WA01 boundary interface from the same weighted donor. -/
theorem weightedPairComplexity_to_actual_WA01
    (hRH : RiemannHypothesis)
    (Z : CriticalZeroCountSupport)
    (hSqRH : CriticalHighShellRHPairCorrelationSquareMassLaw)
    (hRepro : FlexibleFourthLocalReproductionPort)
    (hTerminal : FlexibleFourthSupToActualTailPort hRH)
    (hPair : CriticalHighShellWeightedPairComplexityRHLogSaving) :
    WA_MONTGOMERY_UNIFORM_BOUNDARY actualPrimeCountingProfile :=
  WA04_MONTGOMERY_LOW_ZERO_ENVELOPE_TAIL.to_WA01
    (weightedPairComplexity_to_actual_WA04
      hRH Z hSqRH hRepro hTerminal hPair)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
