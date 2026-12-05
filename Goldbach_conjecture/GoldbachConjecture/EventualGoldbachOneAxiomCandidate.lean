import GoldbachConjecture.BinaryFourierNativeCandidate
import GoldbachConjecture.EventualGoldbachAxioms

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.EventualGoldbachOneAxiomCandidate

open FiniteCore QuarterScaleArithmetic QuarterScaleReceiving LanglandsAssembly

/-- Reduced soft-A candidate. The existing conditional major-arc adapter is
the only intended project axiom dependency; the finite Fourier split is
provided by the native candidate rather than the old split axiom. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_ONE_AXIOM
    {U : UniversalCompletedLFamily}
    (hcover : DirichletCoverage U)
    (hRH : UNIVERSAL_RH_PLUS U)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_UNIVERSAL_RH_AND_INPUTS
    hcover hRH BinaryFourierNativeCandidate.binaryFourierSplit_native
    EventualGoldbachAxioms.quarterScaleMajorArc_of_primitiveGRH hMinor

theorem GOLDBACH_WEIGHTED_QUARTER_MARGIN_OF_UNIVERSAL_RH_ONE_AXIOM
    {U : UniversalCompletedLFamily}
    (hcover : DirichletCoverage U)
    (hRH : UNIVERSAL_RH_PLUS U)
    (hMinor : GOLDBACH_QUARTER_SCALE_MINOR_ARC_MARGIN) :
    QuarterScaleMargin weightedCount :=
  weightedMargin_of_majorArc_and_minorMargin
    BinaryFourierNativeCandidate.binaryFourierSplit_native
    (EventualGoldbachAxioms.quarterScaleMajorArc_of_primitiveGRH
      (primitiveGRH_of_universal hcover hRH))
    hMinor

end GoldbachConjecture.EventualGoldbachOneAxiomCandidate
