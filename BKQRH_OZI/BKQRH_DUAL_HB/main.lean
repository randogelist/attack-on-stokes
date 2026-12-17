import BKQRH_DUAL_HB.Spine.B08_NativeRealAxis
import BKQRH_DUAL_HB.Spine.B01_NativeReceiver

namespace BKQRHDualHB
open BKQ BKQ.RHRamanujan CX01OZDI

theorem native_equivalence : DualWeakHB rrSine ↔ OZDI.Statement :=
  rr_axis_equivalence_r67 native_real_axis

theorem master (D : CanonicalBKQROddData)
    (U : OZDI.ZeroFamily) (hu : OZDI.URH U)
    (hc : OZDI.CX_ZERO_COVER U) (h : CX_BKQRH) :
    DualWeakHB rrSine :=
  conditional_receiver D U hu hc native_real_axis h

end BKQRHDualHB
#print axioms BKQRHDualHB.master
