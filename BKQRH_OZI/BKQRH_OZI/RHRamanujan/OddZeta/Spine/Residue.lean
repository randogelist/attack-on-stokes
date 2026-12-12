import BKQRH_OZI.RHRamanujan.Spine.Satake
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.OZIImplication
import BKQRH_OZI.RHRamanujan.OddZeta.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Vanishing canonical exceptional residue implies literal irrationality of
all positive-index odd zeta values. -/
theorem rho_zero_implies_all_odd
    (D : CanonicalBKQRData) (h : D.rho = 0) :
    AllOddIrrational := by
  apply BKQ.all_odd_of_ozi
  exact D.ozi_iff_rho_zero.mpr h

/-- The direct literal odd-zeta version of the positive-residue criterion. -/
theorem rho_zero_iff_all_odd
    (D : CanonicalBKQROddData) :
    D.toCanonicalBKQRData.rho = 0 ↔ AllOddIrrational := by
  constructor
  · exact rho_zero_implies_all_odd D.toCanonicalBKQRData
  · exact D.allOdd_to_rho_zero

/-- The rank-one BKQR Ramanujan condition is exactly universal odd-zeta
irrationality. -/
theorem ramanujan_iff_all_odd
    (D : CanonicalBKQROddData) :
    RAM_BKQR D.toCanonicalBKQRData ↔ AllOddIrrational :=
  (ramanujan_iff_rho_zero D.toCanonicalBKQRData).trans
    (rho_zero_iff_all_odd D)

end BKQ.RHRamanujan
