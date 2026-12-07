import AttackOnTPC.ConjecturalNativeEndpointEdges
import MasterPackage.SectorIdentity

set_option autoImplicit false
noncomputable section

namespace MasterPackage.RegisteredTwinRibs

open LanglandsAssembly
open AttackOnTPC
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ConjecturalClosure
open SectorIdentity

/-!
# Registered twin-sector representation ribs

This module connects the MASTER_PACKAGE twin sector to the exact registered
A-Tierable HVR/AHVR endpoint objects already present in the project.

No identification is asserted unconditionally.  The only new inputs are the
object-matching maps that identify one exact TPC moment sequence with the
registered endpoint coordinates.  Once those maps are supplied, every edge
below is inherited from existing proved TPC equivalences.
-/

/-- Object-matching packet for one exact twin-prime moment readout. -/
structure TwinRegisteredEndpointIdentifications
    (A : ℕ → ℝ) where
  exactRatioReadout :
    ExactRatioReadout A
  bernstein :
    BernsteinMomentIdentification
      A REGISTERED_AX_INPUTS.AX_HVR_BERNSTEIN
  positiveHVR :
    PositiveHVRMomentIdentification
      A REGISTERED_AX_INPUTS.AX_HVR_RESOLVENT
  principalAHVR :
    PrincipalAHVRTraceIdentification
      A REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVR
  principalAHVRPNT :
    PrincipalAHVRPNTZeroIdentification
      A REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVRPNT

/-- Registered HVR Bernstein edge for the selected AX object. -/
abbrev REGISTERED_HVR_BERNSTEIN_EDGE : Prop :=
  BernsteinRadiusOne REGISTERED_AX_INPUTS.AX_HVR_BERNSTEIN

/-- Registered positive HVR moment edge. -/
abbrev REGISTERED_HVR_RESOLVENT_EDGE : Prop :=
  PositiveHVRMomentEdge REGISTERED_AX_INPUTS.AX_HVR_RESOLVENT

/-- Registered principal AHVR trace edge. -/
abbrev REGISTERED_PRINCIPAL_AHVR_EDGE : Prop :=
  PrincipalAHVRTraceEdge REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVR

/-- Registered principal AHVRPNT zero-statistic edge. -/
def REGISTERED_PRINCIPAL_AHVRPNT_EDGE
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) : Prop :=
  PrincipalAHVRPNTZeroEdge
    REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVRPNT
    I.principalAHVRPNT.tests

/-- The MASTER_PACKAGE twin-sector proposition is the existing GP tail floor. -/
theorem master_twin_sector_eq_gp_tail :
    AHVRSectorStatement
      (Classical.choice (show Nonempty UniversalCompletedLFamily from inferInstance))
      REGISTERED_AX_INPUTS
      .twinPair =
      ArithmeticSpecialisations.TwinGPTailSector := by
  rfl

/--
The master twin sector is equivalent to the registered HVR Bernstein edge.
The universal-family parameter is irrelevant in this sector.
-/
theorem MASTER_TWIN_IFF_REGISTERED_HVR_BERNSTEIN
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_BERNSTEIN_EDGE := by
  change AttackOnTPC.GPTailFloor ↔
    BernsteinRadiusOne REGISTERED_AX_INPUTS.AX_HVR_BERNSTEIN
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_BERNSTEIN_RADIUS_ONE
        A I.exactRatioReadout
        REGISTERED_AX_INPUTS.AX_HVR_BERNSTEIN
        I.bernstein)

/-- The master twin sector is equivalent to the registered positive HVR edge. -/
theorem MASTER_TWIN_IFF_REGISTERED_HVR_RESOLVENT
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_RESOLVENT_EDGE := by
  change AttackOnTPC.GPTailFloor ↔
    PositiveHVRMomentEdge REGISTERED_AX_INPUTS.AX_HVR_RESOLVENT
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_POSITIVE_HVR_MOMENT_EDGE
        A I.exactRatioReadout
        REGISTERED_AX_INPUTS.AX_HVR_RESOLVENT
        I.positiveHVR)

/-- The master twin sector is equivalent to the registered principal AHVR edge. -/
theorem MASTER_TWIN_IFF_REGISTERED_PRINCIPAL_AHVR
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVR_EDGE := by
  change AttackOnTPC.GPTailFloor ↔
    PrincipalAHVRTraceEdge REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVR
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_PRINCIPAL_AHVR_TRACE_EDGE
        A I.exactRatioReadout
        REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVR
        I.principalAHVR)

/-- The master twin sector is equivalent to the registered principal AHVRPNT edge. -/
theorem MASTER_TWIN_IFF_REGISTERED_PRINCIPAL_AHVRPNT
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVRPNT_EDGE A I := by
  change AttackOnTPC.GPTailFloor ↔
    PrincipalAHVRPNTZeroEdge
      REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVRPNT
      I.principalAHVRPNT.tests
  exact
    AttackOnTPC.TPC_IFF_GP_TAIL_FLOOR.symm.trans
      (TPC_IFF_PRINCIPAL_AHVRPNT_ZERO_EDGE
        A I.exactRatioReadout
        REGISTERED_AX_INPUTS.AX_PRINCIPAL_AHVRPNT
        I.principalAHVRPNT)

/--
First concrete representation atlas for one MASTER_PACKAGE sector.
All four registered endpoint faces are equivalent to the same twin-sector law.
-/
theorem REGISTERED_TWIN_REPRESENTATION_ATLAS
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : TwinRegisteredEndpointIdentifications A) :
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_BERNSTEIN_EDGE) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_HVR_RESOLVENT_EDGE) ∧
    ((AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVR_EDGE) ∧
    (AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair ↔
      REGISTERED_PRINCIPAL_AHVRPNT_EDGE A I))) := by
  exact
    ⟨MASTER_TWIN_IFF_REGISTERED_HVR_BERNSTEIN U A I,
      ⟨MASTER_TWIN_IFF_REGISTERED_HVR_RESOLVENT U A I,
        ⟨MASTER_TWIN_IFF_REGISTERED_PRINCIPAL_AHVR U A I,
          MASTER_TWIN_IFF_REGISTERED_PRINCIPAL_AHVRPNT U A I⟩⟩⟩

#print axioms MasterPackage.RegisteredTwinRibs.REGISTERED_TWIN_REPRESENTATION_ATLAS

end MasterPackage.RegisteredTwinRibs
