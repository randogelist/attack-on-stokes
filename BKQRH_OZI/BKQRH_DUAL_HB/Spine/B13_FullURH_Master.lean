import BKQRH_DUAL_HB.Spine.B12_FullURH
import BKQRH_DUAL_HB.main

namespace BKQRHDualHB
open CX01OZDI

theorem full_urh_master
    (Admissible : OZDI.ZeroFamily → Prop)
    (hfull : FullURH Admissible)
    (hadmit : Admissible kernelFamily) :
    OZDI.Statement ∧ DualWeakHB rrSine ∧ BKQ.AllOddIrrational := by
  have ho := full_urh_to_ozdi Admissible hfull hadmit
  exact ⟨ho, native_equivalence.mpr ho,
    (full_urh_transfer Admissible hfull hadmit).mpr ho⟩

-- Audit: under full URH, admitting this family is already sufficient
-- for OZDI. No independent admission is asserted here.
theorem admission_sufficient
    (Admissible : OZDI.ZeroFamily → Prop)
    (hfull : FullURH Admissible) :
    Admissible kernelFamily → OZDI.Statement :=
  full_urh_to_ozdi Admissible hfull

end BKQRHDualHB
#print axioms BKQRHDualHB.full_urh_master
#print axioms BKQRHDualHB.admission_sufficient
