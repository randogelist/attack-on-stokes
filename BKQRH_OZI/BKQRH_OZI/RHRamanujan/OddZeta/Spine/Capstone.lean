import BKQRH_OZI.RHRamanujan.Spine.Capstone
import BKQRH_OZI.RHRamanujan.OddZeta.Spine.Residue

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- BKQRH directly implies irrationality of every positive-index odd zeta
value.  The reverse literal arithmetic provider is unnecessary here. -/
theorem bkqrh_implies_all_odd
    (D : CanonicalBKQRData) :
    CX_BKQRH → AllOddIrrational := by
  intro h
  have hRam : RAM_BKQR D :=
    ((bkqrh_iff_rh_and_rank_one_ramanujan D).mp h).2
  exact rho_zero_implies_all_odd D
    ((ramanujan_iff_rho_zero D).mp hRam)

/-- Literal odd-zeta form of the GOLD BKQRH decomposition. -/
theorem bkqrh_iff_rh_and_all_odd_irrational
    (D : CanonicalBKQROddData) :
    CX_BKQRH ↔ RHZeta ∧ AllOddIrrational := by
  constructor
  · intro h
    have hs : RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData :=
      (bkqrh_iff_rh_and_rank_one_ramanujan
        D.toCanonicalBKQRData).mp h
    exact ⟨hs.1, (ramanujan_iff_all_odd D).mp hs.2⟩
  · rintro ⟨hRH, hOdd⟩
    apply (bkqrh_iff_rh_and_rank_one_ramanujan
      D.toCanonicalBKQRData).mpr
    exact ⟨hRH, (ramanujan_iff_all_odd D).mpr hOdd⟩

/-- Symmetric orientation requested for the literal arithmetic capstone. -/
theorem rh_and_all_odd_irrational_iff_bkqrh
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ AllOddIrrational) ↔ CX_BKQRH :=
  (bkqrh_iff_rh_and_all_odd_irrational D).symm

end BKQ.RHRamanujan
