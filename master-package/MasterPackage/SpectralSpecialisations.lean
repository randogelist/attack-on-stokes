import LanglandsAssembly.AHVRPNTATierToSharp
import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SpectralSpecialisations

open LanglandsAssembly

/--
Internal zero-line sector expressed as universal Cayley zero loss.  This is not
the Universal-RH challenger itself; the project already proves the equivalence.
-/
abbrev ZeroLineSector
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily) : Prop :=
  UniversalCayleyZeroLoss A U

/-- Existing universal Cayley equivalence closes the zero-line challenger exit. -/
theorem ZERO_LINE_TO_UNIVERSAL_RH
    (A : ATierGrandRHStructural.IdentityPackage)
    (U : UniversalCompletedLFamily)
    (h : ZeroLineSector A U) :
    UNIVERSAL_RH_PLUS U :=
  (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss A U).mpr h

/--
Internal one-point sector: the registered principal AHVRPNT contract has been
lifted character-wise and identified with the literal sharp-cutoff statistics.
-/
abbrev OnePointSector : Prop :=
  AHVRPNTATierToSharp.SharpLiftConditions

/-- Existing A-Tier-to-sharp theorem closes the AHVRPNT challenger exit. -/
theorem ONE_POINT_TO_SHARP_AHVRPNT
    (h : OnePointSector) :
    AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL :=
  AHVRPNTATierToSharp.AHVRPNT_SHARP_OF_A_TIER_LIFT_CONDITIONS h

end MasterPackage.SpectralSpecialisations
