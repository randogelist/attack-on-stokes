import BKQRH_OZDI.GARH.Projections

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.AutomorphicRH
open BKQ
open BKQ
open BKQ.RHRamanujan.Literature

theorem GARH_implies_OZDI
    (A : AutomorphicGRCInterface)
    (hGARH : CX_GARH A) :
    OZDI.Statement := by
  have hGR : CX_GRC A := GARH_implies_GR A hGARH
  have hRH : RH_BKQR_AUTO :=
    GARH_implies_RH_BKQR_AUTO A hGARH
  exact GR_RH_BKQR_AUTO_implies_OZDI A hGR hRH

#print axioms GARH_implies_OZDI

end BKQRH_OZDI.GARH
