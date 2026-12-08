import MasterPackage.QualitativeFiniteWitnessMaster_uncompiled
import MasterPackage.MixedPrimeCompositePatterns_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.QualitativeMixedPatternTransport

open LanglandsAssembly SectorIdentity
open ChallengerDefinitions QualitativeFiniteWitnessMaster
open AffineLocalDichotomy MixedPrimeCompositePatterns

/-!
SOURCE ONLY — UNCOMPILED.
Reassemble the exact qualitative master with two stronger-looking but
equivalent Dickson consequences. The finite obstruction theorem is
unconditional; the prime-distribution direction is conditional.
No AHVR, Herglotz, singular-series, or Collatz bridge is presumed.
-/

theorem QUALITATIVE_MASTER_IFF_MIXED_PATTERN_CHALLENGERS
    (U : UniversalCompletedLFamily) :
    QualitativeFiniteSmallness U ↔
      CHALLENGER_UNIVERSAL_RH U ∧ MixedPatternLaw ∧
        CHALLENGER_STRONG_GOLDBACH := by
  constructor
  · intro h
    obtain ⟨hr, hd, hg⟩ :=
      (QUALITATIVE_FINITE_MASTER_IFF_THREE_CHALLENGERS U).mp h
    exact ⟨hr, DICKSON_IFF_MIXED_PRIME_COMPOSITE_PATTERNS.mp hd, hg⟩
  · rintro ⟨hr, hm, hg⟩
    exact QUALITATIVE_FINITE_SMALLNESS_OF_CHALLENGERS U hr
      (DICKSON_IFF_MIXED_PRIME_COMPOSITE_PATTERNS.mpr hm) hg

theorem QUALITATIVE_MASTER_TO_EXACT_LOCAL_GLOBAL_DICHOTOMY
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    ∀ S : FiniteAffineSystem, S.Nonempty → S.PositiveSlopes →
      (S.Admissible ↔ CofinalPrimePatterns S) :=
  DICKSON_IFF_LOCAL_GLOBAL_PRIME_PATTERN_DICHOTOMY.mp
    (QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON U h)

/-- Every finite mixed pattern has a witness past an arbitrary bound,
conditional on the existing qualitative master. -/
theorem QUALITATIVE_MASTER_TO_MIXED_PATTERNS
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    MixedPatternLaw :=
  ((QUALITATIVE_MASTER_IFF_MIXED_PATTERN_CHALLENGERS U).mp h).2.1

#print axioms QUALITATIVE_MASTER_IFF_MIXED_PATTERN_CHALLENGERS
#print axioms QUALITATIVE_MASTER_TO_EXACT_LOCAL_GLOBAL_DICHOTOMY
#print axioms QUALITATIVE_MASTER_TO_MIXED_PATTERNS

end MasterPackage.QualitativeMixedPatternTransport
