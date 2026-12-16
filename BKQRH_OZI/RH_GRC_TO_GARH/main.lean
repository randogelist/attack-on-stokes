import RH_GRC_TO_GARH.Spine.DerivativeLayers
import RH_GRC_TO_GARH.Spine.ArithmeticInversion
import RH_GRC_TO_GARH.Spine.Receivers
import BKQRH_OZDI.GARH.OZDI

namespace RH_GRC_TO_GARH
open BKQRH_OZDI.GARH BKQRH_OZDI.AutomorphicRH
open BKQ.RHRamanujan.Literature

/-- Explicit unresolved bridge, not an axiom or a derived consequence of RH. -/
theorem conditional_GARH
    (A : AutomorphicGRCInterface)
    (hRH : RiemannHypothesis)
    (hGR : CX_GRC A)
    (hBridge : RiemannHypothesis → CX_GRC A → RH_BKQR_AUTO) :
    CX_GARH A :=
  GR_and_RH_BKQR_AUTO_implies_GARH A hGR (hBridge hRH hGR)

theorem conditional_OZDI
    (A : AutomorphicGRCInterface)
    (hRH : RiemannHypothesis)
    (hGR : CX_GRC A)
    (hBridge : RiemannHypothesis → CX_GRC A → RH_BKQR_AUTO) :
    OZDI.Statement :=
  GARH_implies_OZDI A (conditional_GARH A hRH hGR hBridge)

#print axioms conditional_GARH
#print axioms conditional_OZDI
end RH_GRC_TO_GARH
