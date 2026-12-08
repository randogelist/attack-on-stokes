import MasterPackage.LanglandsPLSICore_uncompiled
import MasterPackage.NativeStrippingFrontdoorV33
import LanglandsAssembly.NativeImports.ExactMaster

set_option autoImplicit false
noncomputable section

namespace MasterPackage.LanglandsIntegration

open LanglandsAssembly
open LanglandsAssembly.NativeImports
open PoissonLelongTopLevel
open SectorIdentity
open SectorIdentityMinimal
open MomentBKQRRib
open AHVRCanonicalGPBridgeV26
open CanonicalAllSectorGPMasterV28
open InterpolatingSeriesBKQRHerglotzRib
open GenuineHerglotz
open PublicFrontdoorV21
open NativeStrippingFrontdoorV33
open NativeCayleyMinimalAX
open LanglandsPLSICore

/-!
# Combined master front door

Use the strict Langlands master package's own universal family rather
than an independently chosen universal family. Its reverse embedding
is separate from its Grand-to-Universal forward transport.
-/

/-- Universal conservation is equivalent to Grand RH when both
cross-family transports are supplied by the exact same families. -/
theorem UNIVERSAL_PLSI_IFF_GRAND_RH
    (C : ExactMasterContext)
    (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ GRAND_RH_PLUS C.langlandsFamily := by
  constructor
  · intro h
    exact UNIVERSAL_RH_PLUS_TO_GRAND_RH_PLUS E
      ((PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
        M.universalFamily M.universalAdapter).mp h)
  · intro h
    exact (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH
      M.universalFamily M.universalAdapter).mpr
      (GRAND_RH_PLUS_TO_UNIVERSAL_RH_PLUS C.cayleyIdentities
        M.grandToUniversalTransport h)

/-- The existing strict consequence bundle follows from the shared spectral
coordinate. The affine and reflection laws are not used in this direction. -/
def langlandsPropertiesOfUniversalPLSI
    (C : ExactMasterContext)
    (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (h : GlobalConservation M.universalAdapter) :
    ExactMasterFormalProperties C M :=
  EXACT_MASTER_FORMAL_PROPERTIES C M
    ((UNIVERSAL_PLSI_IFF_GRAND_RH C M E).mp h)

/-- The native V33 front door, with the zero-line GP premise replaced by PLSI.
No conjecture is promoted by the replacement. -/
theorem SIEG_UND_HEIL_PLSI_MASTER_CLOSURE
    (U : UniversalCompletedLFamily)
    (D : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders U)
    (G : GlobalPLSIAdapter U.nontrivialZero)
    (h : MASTER_PLSI_AFFINE_REFLECTION
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P G)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData (canonicalAllSectorHausdorffData
        U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) D.toHerglotzData) :
    PublicFrontdoorV31.NativeCayleyThreeSectorGPPublicClosureResultV31
      U D P S :=
  NATIVE_CAYLEY_MASTER_PACKAGE_THREE_SECTOR_GP_PUBLIC_CONDITIONAL_CLOSURE_V33
    U D P
    ((THREE_SECTOR_GP_IFF_PLSI_AFFINE_REFLECTION
      U NATIVE_CAYLEY_MINIMAL_AX_INPUTS P G).mpr h) S

/-- Integrated conditional capstone: original five formulations and six
challengers (in the V33 result) plus the strict Langlands consequence record.
The latter includes Grand RH, global/local PLSI, finite-place Ramanujan,
AHVRPNT exhaustion, prime-Laguerre, QQRH and arithmetic/functional atlases.
No proof of any provider is claimed. -/
theorem SIEG_UND_HEIL_LANGLANDS_MASTER_CLOSURE
    (C : ExactMasterContext)
    (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily)
    (D : GenuineHerglotzData)
    (P : ExplicitAHVRGPProviders M.universalFamily)
    (h : MASTER_PLSI_AFFINE_REFLECTION
      M.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS P M.universalAdapter)
    (S : BKQRHerglotzInterpolatingSeriesExpansion
      (derivedBKQRData (canonicalAllSectorHausdorffData
        M.universalFamily NATIVE_CAYLEY_MINIMAL_AX_INPUTS P)) D.toHerglotzData) :
    PublicFrontdoorV31.NativeCayleyThreeSectorGPPublicClosureResultV31
      M.universalFamily D P S ∧ Nonempty (ExactMasterFormalProperties C M) :=
  ⟨SIEG_UND_HEIL_PLSI_MASTER_CLOSURE
      M.universalFamily D P M.universalAdapter h S,
    ⟨langlandsPropertiesOfUniversalPLSI C M E h.1⟩⟩

end MasterPackage.LanglandsIntegration

#print axioms MasterPackage.LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
#print axioms MasterPackage.LanglandsIntegration.langlandsPropertiesOfUniversalPLSI
#print axioms MasterPackage.LanglandsIntegration.SIEG_UND_HEIL_PLSI_MASTER_CLOSURE
#print axioms MasterPackage.LanglandsIntegration.SIEG_UND_HEIL_LANGLANDS_MASTER_CLOSURE
