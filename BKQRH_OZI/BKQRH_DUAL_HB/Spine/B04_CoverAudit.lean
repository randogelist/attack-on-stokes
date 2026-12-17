import OZDI.main

namespace BKQRHDualHB
open BKQ BKQ.RHRamanujan

theorem cover_implies_extension (U : OZDI.ZeroFamily)
    (hu : OZDI.URH U) (hc : OZDI.CX_ZERO_COVER U) :
    AllOddIrrational → OZDI.Statement :=
  OZDI.receiver U hu hc

theorem cover_of_extension (U : OZDI.ZeroFamily)
    (hbase : ∃ L : U.Object, U.zero L (1 / 2 : ℂ))
    (he : AllOddIrrational → OZDI.Statement) :
    OZDI.CX_ZERO_COVER U := by
  intro ho
  have hr := OZDI.residue_zero_iff.mpr (he ho)
  obtain ⟨L, hL⟩ := hbase
  exact ⟨L, by simpa [hr] using hL⟩

theorem cover_iff_extension (U : OZDI.ZeroFamily)
    (hu : OZDI.URH U)
    (hbase : ∃ L : U.Object, U.zero L (1 / 2 : ℂ)) :
    OZDI.CX_ZERO_COVER U ↔ (AllOddIrrational → OZDI.Statement) :=
  ⟨cover_implies_extension U hu, cover_of_extension U hbase⟩

end BKQRHDualHB
#print axioms BKQRHDualHB.cover_iff_extension
