import MasterPackage.GPTraceMomentRib

set_option autoImplicit false
noncomputable section

namespace MasterPackage.CanonicalGPHVRRib

open SectorIdentity
open MomentBKQRRib
open GPTraceMomentRib

/-!
# Canonical GP/HVR coordinate rib

`GPTraceMomentData` and `HausdorffMomentData` carry the same coordinate shapes:

  MasterSector -> cutoff -> moment index -> real value,

with the same target tower.  A canonical GP object can therefore be derived
from one Hausdorff tower without an external coordinate-identification packet.
-/

/-- The GP trace-moment object canonically carried by one Hausdorff tower. -/
def gpTraceDataOfHausdorff
    (M : HausdorffMomentData) : GPTraceMomentData where
  traceMoment := M.moment
  targetTraceMoment := M.targetMoment

/-- Definitional exact coordinate identification of the canonical GP object. -/
def canonicalGPHVRIdentification
    (M : HausdorffMomentData) :
    GPTraceHausdorffIdentification (gpTraceDataOfHausdorff M) M where
  traceMoment_eq := by
    intro sector r m
    rfl
  targetTraceMoment_eq := by
    intro sector m
    rfl

/-- Pointwise GP/HVR equivalence is definitional for the canonical carrier. -/
theorem CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
    (M : HausdorffMomentData)
    (sector : MasterSector) :
    GPTraceMomentAt (gpTraceDataOfHausdorff M) sector ↔
      HVRMomentAt M sector := by
  rfl

/-- Full GP/HVR formulation equivalence is definitional for the canonical carrier. -/
theorem CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT
    (M : HausdorffMomentData) :
    GPTraceMomentFormulation (gpTraceDataOfHausdorff M) ↔
      HVRMomentFormulation M := by
  rfl

#print axioms MasterPackage.CanonicalGPHVRRib.CANONICAL_GP_TRACE_MOMENT_AT_IFF_HVR_MOMENT_AT
#print axioms MasterPackage.CanonicalGPHVRRib.CANONICAL_GP_TRACE_MOMENT_IFF_HVR_MOMENT

end MasterPackage.CanonicalGPHVRRib
