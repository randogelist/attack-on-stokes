import BKQRH_OZI.RHRamanujan.Literature.Converse.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Literature.Converse

universe u v w

theorem BKQRH_IMPLIES_CX_GRC_AND_CX_RH
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_BKQRH → CX_GRC A ∧ CX_RH :=
  bkqrh_to_grc_rh A D hGR

theorem CX_RH_AND_ALL_ODD_IMPLY_BKQRH
    (D : CanonicalBKQROddData) :
    CX_RH ∧ AllOddIrrational → CX_BKQRH :=
  rh_odd_to_bkqrh D

theorem ALL_ODD_IMPLIES_CX_GRC
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    AllOddIrrational → CX_GRC A :=
  odd_to_grc A D hGR

theorem CX_RH_AND_ALL_ODD_IMPLY_FULL_REVERSE_CHAIN
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    CX_RH ∧ AllOddIrrational → CX_BKQRH ∧ (CX_GRC A ∧ CX_RH) :=
  rh_odd_to_reverse_chain A D hGR

theorem CX_GRC_AND_CX_RH_IFF_CX_RH_AND_ALL_ODD
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    (CX_GRC A ∧ CX_RH) ↔ (CX_RH ∧ AllOddIrrational) :=
  grc_rh_iff_rh_odd A D hGR

theorem ALL_ODD_TO_BKQRH_IFF_ALL_ODD_TO_CX_RH
    (D : CanonicalBKQROddData) :
    (AllOddIrrational → CX_BKQRH) ↔ (AllOddIrrational → CX_RH) :=
  odd_to_bkqrh_iff_odd_to_rh D

theorem UNRESTRICTED_REVERSE_IFF_ALL_ODD_TO_CX_RH
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    (AllOddIrrational → CX_BKQRH ∧ (CX_GRC A ∧ CX_RH)) ↔
      (AllOddIrrational → CX_RH) :=
  unrestricted_reverse_iff_odd_to_rh A D hGR

end BKQ.RHRamanujan.Literature.Converse

#print axioms BKQ.RHRamanujan.Literature.Converse.BKQRH_IMPLIES_CX_GRC_AND_CX_RH
#print axioms BKQ.RHRamanujan.Literature.Converse.CX_RH_AND_ALL_ODD_IMPLY_BKQRH
#print axioms BKQ.RHRamanujan.Literature.Converse.ALL_ODD_IMPLIES_CX_GRC
#print axioms BKQ.RHRamanujan.Literature.Converse.CX_RH_AND_ALL_ODD_IMPLY_FULL_REVERSE_CHAIN
#print axioms BKQ.RHRamanujan.Literature.Converse.CX_GRC_AND_CX_RH_IFF_CX_RH_AND_ALL_ODD
#print axioms BKQ.RHRamanujan.Literature.Converse.ALL_ODD_TO_BKQRH_IFF_ALL_ODD_TO_CX_RH
#print axioms BKQ.RHRamanujan.Literature.Converse.UNRESTRICTED_REVERSE_IFF_ALL_ODD_TO_CX_RH
