import MasterPackage.ZeroLineSectorGPRib
import LanglandsAssembly.PLSIAxiomaticMaster

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SpectralTransportEdges_uncompiled

open LanglandsAssembly SectorIdentity SectorIdentityMinimal
open ZeroLineSectorGPRib GPTraceMomentRib
open ATierGrandRHStructural PoissonLelongTopLevel PLSIAxiomatic

/-! SOURCE ONLY — UNCOMPILED.
Connect the literal master zero-line trace to the existing Dedekind / Grand RH
and Satake transport spine. The full family-equivalence conditions and
cofinal HVR-Satake transport are explicit; the edge does not assert that
Dedekind RH alone or RH alone implies generalized Ramanujan. -/

theorem ZERO_LINE_GP_IFF_DEDEKIND_RH_OF_FULL_ALIGNMENT
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    (P : ZeroLineTaskPresentation C.forward.universalFamily) :
    GPTraceMomentAt (zeroLineTraceData A C.forward.universalFamily P) .zeroLine ↔
      DEDEKIND_RH C.forward.dedekindFamily := by
  exact (ZERO_LINE_SECTOR_IFF_TRACE A C.forward.universalFamily P).symm.trans
    ((UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      A C.forward.universalFamily).symm.trans
      C.fullEquivalenceChain.universalRHPlus_iff_dedekindRH)

theorem ZERO_LINE_GP_IFF_GRAND_RH_OF_FULL_ALIGNMENT
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    (P : ZeroLineTaskPresentation C.forward.universalFamily) :
    GPTraceMomentAt (zeroLineTraceData A C.forward.universalFamily P) .zeroLine ↔
      GRAND_RH_PLUS C.forward.langlandsFamily := by
  exact (ZERO_LINE_SECTOR_IFF_TRACE A C.forward.universalFamily P).symm.trans
    ((UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
      A C.forward.universalFamily).symm.trans
      C.fullEquivalenceChain.universalRHPlus_iff_grandRHPlus)

theorem ZERO_LINE_GP_TO_RAMANUJAN_OF_SATAKE_TRANSPORT
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    (P : ZeroLineTaskPresentation C.forward.universalFamily)
    (H : HVRPositiveResolvent) {V : Type} (S : V → SatakeDatum)
    (T : HVRSatakeCofinalTransport H C.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v))
    (hGP : GPTraceMomentAt
      (zeroLineTraceData A C.forward.universalFamily P) .zeroLine) :
    RAMANUJAN_GL S :=
  GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
    H C.forward.langlandsFamily S T hU
    ((ZERO_LINE_GP_IFF_GRAND_RH_OF_FULL_ALIGNMENT C P).mp hGP)

theorem ZERO_LINE_GP_TO_DEDEKIND_GRAND_RAMANUJAN
    {A : IdentityPackage}
    (C : PotentiallyATierableUniversalClosure.FullEquivalenceConditions A)
    (P : ZeroLineTaskPresentation C.forward.universalFamily)
    (H : HVRPositiveResolvent) {V : Type} (S : V → SatakeDatum)
    (T : HVRSatakeCofinalTransport H C.forward.langlandsFamily S)
    (hU : ∀ v, CentralCharacterUnitary (S v))
    (hGP : GPTraceMomentAt
      (zeroLineTraceData A C.forward.universalFamily P) .zeroLine) :
    DEDEKIND_RH C.forward.dedekindFamily ∧
      GRAND_RH_PLUS C.forward.langlandsFamily ∧ RAMANUJAN_GL S :=
  ⟨(ZERO_LINE_GP_IFF_DEDEKIND_RH_OF_FULL_ALIGNMENT C P).mp hGP,
    (ZERO_LINE_GP_IFF_GRAND_RH_OF_FULL_ALIGNMENT C P).mp hGP,
    ZERO_LINE_GP_TO_RAMANUJAN_OF_SATAKE_TRANSPORT C P H S T hU hGP⟩

end MasterPackage.SpectralTransportEdges_uncompiled
