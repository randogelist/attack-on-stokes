import BKQRH_OZDI.Spine.ArithmeticRH

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.AutomorphicRH

open BKQRH_OZDI.ArithmeticRH
open BKQ.RHRamanujan.Literature

universe u v w

/-- Working arithmetic RH input in the odd-zeta specialization.
The universal automorphic extension is a separate strengthening. -/
def RH_BKQR_AUTO : Prop :=
  CX_RH_BKQR_ARITH

theorem RH_BKQR_AUTO_implies_OZDI
    (hRH : RH_BKQR_AUTO) :
    OZDI.Statement :=
  conditional_OZDI hRH

theorem GR_RH_BKQR_AUTO_implies_OZDI
    (A : AutomorphicGRCInterface.{u, v, w})
    (_hGR : CX_GRC A)
    (hRH : RH_BKQR_AUTO) :
    OZDI.Statement :=
  RH_BKQR_AUTO_implies_OZDI hRH

#print axioms RH_BKQR_AUTO_implies_OZDI
#print axioms GR_RH_BKQR_AUTO_implies_OZDI

end BKQRH_OZDI.AutomorphicRH
