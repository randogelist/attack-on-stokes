import GoldbachConjecture.UnifiedSpectralCertificate
import GoldbachConjecture.HypothesizedEndpoints

set_option autoImplicit false
noncomputable section

namespace GoldbachConjecture.UnifiedSpectralGoldbachAxioms

open QuarterScaleArithmetic UnifiedSpectralCertificate LanglandsAssembly

/-- One explicit hypothesis, reusing the two old adapters. No new axiom. -/
theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_SPECTRAL_CERTIFICATE
    {U : UniversalCompletedLFamily}
    (h : GOLDBACH_UNIFIED_SPECTRAL_CERTIFICATE U) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_SPECTRAL_AND_ADAPTERS h
    EventualGoldbachAxioms.binaryFourierSplit
    EventualGoldbachAxioms.quarterScaleMajorArc_of_primitiveGRH

theorem EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_GRAM_CONSTRUCTION
    {U : UniversalCompletedLFamily}
    (h : GOLDBACH_UNIFIED_GRAM_CONSTRUCTION U) :
    EventualStrongGoldbach :=
  EVENTUAL_STRONG_GOLDBACH_OF_UNIFIED_SPECTRAL_CERTIFICATE
    ((gram_iff_spectral U).mp h)

end GoldbachConjecture.UnifiedSpectralGoldbachAxioms
