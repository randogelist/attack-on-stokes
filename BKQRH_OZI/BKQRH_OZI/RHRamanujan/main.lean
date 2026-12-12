import BKQRH_OZI.RHRamanujan.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/--
The formal target corresponding to the B-tier GOLD identity

  BKQRH ↔ RHζ ∧ rank-one BKQR Ramanujan.

The canonical BKQR split and residue decoder are explicit fields of `D`.
No unresolved `URH → Ramanujan` transport is consumed here.
-/
theorem BKQRH_IFF_RH_AND_RANK_ONE_RAMANUJAN
    (D : CanonicalBKQRData) :
    CX_BKQRH ↔ RHZeta ∧ RAM_BKQR D :=
  bkqrh_iff_rh_and_rank_one_ramanujan D

/-- Requested symmetric orientation. -/
theorem RH_AND_RANK_ONE_RAMANUJAN_IFF_BKQRH
    (D : CanonicalBKQRData) :
    (RHZeta ∧ RAM_BKQR D) ↔ CX_BKQRH :=
  rh_and_rank_one_ramanujan_iff_bkqrh D

end BKQ.RHRamanujan

#print axioms BKQ.RHRamanujan.BKQRH_IFF_RH_AND_RANK_ONE_RAMANUJAN
#print axioms BKQ.RHRamanujan.RH_AND_RANK_ONE_RAMANUJAN_IFF_BKQRH
