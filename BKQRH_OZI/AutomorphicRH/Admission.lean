import BKQRH_OZDI.Spine.ArithmeticRH

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.AutomorphicRH

open BKQRH_OZDI.ArithmeticRH
open BKQ.RHRamanujan.Literature

universe u v w

/-- Working automorphic arithmetic RH input, in its GL(1)/Q
odd-zeta-jet specialization. The genuinely universal automorphic
extension is a separate strengthening; this endpoint is the exact
specialization required by the OZDI receiver. -/
def RH_BKQR_AUTO : Prop :=
  CX_RH_BKQR_ARITH

/-- The arithmetic RH specialization supplies the exact OZDI jet
nonvanishing receiver. -/
theorem RH_BKQR_AUTO_implies_OZDI
    (hRH : RH_BKQR_AUTO) :
    OZDI.Statement := by
  exact conditional_OZDI hRH

/-- Two-input admission: GR is retained as the hard-frozen CX01.
In this first OZDI specialization it is not used by the receiver. -/
theorem GR_RH_BKQR_AUTO_implies_OZDI
    (A : AutomorphicGRCInterface.{u, v, w})
    (_hGR : CX_GRC A)
    (hRH : RH_BKQR_AUTO) :
    OZDI.Statement :=
  RH_BKQR_AUTO_implies_OZDI hRH

#print axioms RH_BKQR_AUTO_implies_OZDI
#print axioms GR_RH_BKQR_AUTO_implies_OZDI

end BKQRH_OZDI.AutomorphicRH
