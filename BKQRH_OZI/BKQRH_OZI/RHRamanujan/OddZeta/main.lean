import BKQRH_OZI.RHRamanujan.OddZeta.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Public arithmetic identification of the canonical rank-one Ramanujan
condition. -/
theorem RAM_BKQR_IFF_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    RAM_BKQR D.toCanonicalBKQRData ↔ AllOddIrrational :=
  ramanujan_iff_all_odd D

/-- Public literal odd-zeta orientation of the BKQRH capstone. -/
theorem BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    CX_BKQRH ↔ RHZeta ∧ AllOddIrrational :=
  bkqrh_iff_rh_and_all_odd_irrational D

/-- Public symmetric orientation. -/
theorem RH_AND_ALL_ODD_IRRATIONAL_IFF_BKQRH
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ AllOddIrrational) ↔ CX_BKQRH :=
  rh_and_all_odd_irrational_iff_bkqrh D

end BKQ.RHRamanujan

#print axioms BKQ.RHRamanujan.RAM_BKQR_IFF_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.RH_AND_ALL_ODD_IRRATIONAL_IFF_BKQRH
