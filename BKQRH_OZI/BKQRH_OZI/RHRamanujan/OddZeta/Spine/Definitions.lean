import BKQRH_OZI.RHRamanujan.Spine.Definitions
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.Core

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/--
The canonical BKQR data together with the direct arithmetic half of the
positive-exceptional-residue criterion.  This field is a theorem input, not a
new global axiom: literal irrationality of every odd zeta value forces the
canonical exceptional residue to vanish.
-/
structure CanonicalBKQROddData extends CanonicalBKQRData where
  allOdd_to_rho_zero :
    AllOddIrrational → toCanonicalBKQRData.rho = 0

end BKQ.RHRamanujan
