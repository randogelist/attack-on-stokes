import OZDI.main
import CX_01_RR_OZDI.main

namespace BKQRHDualHB
open BKQ BKQ.RHRamanujan CX01OZDI

theorem conditional_receiver (D : CanonicalBKQROddData)
    (U : OZDI.ZeroFamily) (hu : OZDI.URH U)
    (hc : OZDI.CX_ZERO_COVER U)
    (ha : RRRealAxis riemannZeta) (h : CX_BKQRH) :
    DualWeakHB rrSine :=
  (rr_axis_equivalence_r67 ha).mpr (OZDI.BKQRH_CX_TO_OZDI D h U hu hc)

end BKQRHDualHB
#print axioms BKQRHDualHB.conditional_receiver
