import MasterPackage.RegisteredTwinRibs

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AXTwinLink

open LanglandsAssembly
open AttackOnTPC
open AttackOnTPC.ConjecturalClosure
open SectorIdentity
open RegisteredTwinRibs

/-!
# Minimal registered AX -> twin-sector link

Closing the twin master sector through the registered HVR Bernstein endpoint
requires only:

1. one exact TPC ratio readout;
2. identification of its root-moment coordinates with
   AX_HVR_BERNSTEIN.rootScale;
3. the registered Bernstein radius-one edge.

The additional HVR-resolvent/AHVR/AHVRPNT coordinate identifications used by
the enriched twin representation atlas are not required for master closure.
-/

/-- Minimal coordinate packet for the registered Bernstein twin route. -/
structure RegisteredTwinBernsteinIdentification
    (A : ℕ → ℝ) : Prop where
  exactRatioReadout :
    TraceReceiver.ExactRatioReadout A
  bernstein :
    BernsteinMomentIdentification
      A REGISTERED_AX_INPUTS.AX_HVR_BERNSTEIN

/-- Exact master-twin equivalence to the registered Bernstein edge, minimally. -/
theorem MASTER_TWIN_IFF_REGISTERED_HVR_BERNSTEIN_MINIMAL
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : RegisteredTwinBernsteinIdentification A) :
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

/-- Registered Bernstein radius one closes the twin master sector. -/
theorem MASTER_TWIN_OF_REGISTERED_HVR_BERNSTEIN
    (U : UniversalCompletedLFamily)
    (A : ℕ → ℝ)
    (I : RegisteredTwinBernsteinIdentification A)
    (h : REGISTERED_HVR_BERNSTEIN_EDGE) :
    AHVRSectorStatement U REGISTERED_AX_INPUTS .twinPair :=
  (MASTER_TWIN_IFF_REGISTERED_HVR_BERNSTEIN_MINIMAL U A I).mpr h

#print axioms MasterPackage.AXTwinLink.MASTER_TWIN_OF_REGISTERED_HVR_BERNSTEIN

end MasterPackage.AXTwinLink
