import BKQRH_DUAL_HB.Spine.B11_KernelURH

namespace BKQRHDualHB

-- Interface only: the independently motivated admissibility predicate
-- and proof of kernel admission must be supplied by the full URH theory.
def FullURH (Admissible : OZDI.ZeroFamily → Prop) : Prop :=
  ∀ U : OZDI.ZeroFamily, Admissible U → OZDI.URH U

theorem full_urh_specialization
    (Admissible : OZDI.ZeroFamily → Prop)
    (hfull : FullURH Admissible)
    (hadmit : Admissible kernelFamily) : URH_kernel :=
  hfull kernelFamily hadmit

theorem full_urh_to_ozdi
    (Admissible : OZDI.ZeroFamily → Prop)
    (hfull : FullURH Admissible)
    (hadmit : Admissible kernelFamily) : OZDI.Statement :=
  kernel_urh_to_ozdi (full_urh_specialization Admissible hfull hadmit)

theorem full_urh_transfer
    (Admissible : OZDI.ZeroFamily → Prop)
    (hfull : FullURH Admissible)
    (hadmit : Admissible kernelFamily) :
    BKQ.AllOddIrrational ↔ OZDI.Statement :=
  kernel_transfer (full_urh_specialization Admissible hfull hadmit)

end BKQRHDualHB
#print axioms BKQRHDualHB.full_urh_to_ozdi
#print axioms BKQRHDualHB.full_urh_transfer
