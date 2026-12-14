import BKQRH_OZI.RHRamanujan.Literature.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Literature

universe u v w

/-- The first arrow in the requested chain:
(CX_GRC and CX_RH) -> BKQRH.
CX_GR and the canonical BKQR input data are explicit standing premises.
The automorphic interface must have genuine literature-domain coverage. -/
theorem CX_GRC_AND_CX_RH_IMPLY_BKQRH
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_GRC A ∧ CX_RH → CX_BKQRH :=
  grc_rh_implies_bkqrh A D hGR

/-- The second arrow: BKQRH -> literal universal odd-zeta irrationality.
It needs no CX_GR premise. -/
theorem BKQRH_IMPLIES_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQRData) :
    CX_BKQRH → AllOddIrrational :=
  bkqrh_implies_all_odd D

/-- Master chain, including the intermediate proposition. -/
theorem CX_GRC_AND_CX_RH_IMPLY_BKQRH_AND_ALL_ODD
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_GRC A ∧ CX_RH → CX_BKQRH ∧ AllOddIrrational := by
  intro h
  have hB := grc_rh_implies_bkqrh A D hGR h
  exact ⟨hB, bkqrh_implies_all_odd D hB⟩

/-- Literature-anchored equivalence, conditional on CX_GR. -/
theorem CX_GRC_AND_CX_RH_IFF_BKQRH
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    (CX_GRC A ∧ CX_RH) ↔ CX_BKQRH :=
  grc_rh_iff_bkqrh A D hGR

/-- GRC alone yields the arithmetic conclusion in the same context. -/
theorem CX_GRC_IMPLIES_ALL_ODD_IRRATIONAL
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_GRC A → AllOddIrrational :=
  grc_implies_all_odd A D hGR

/-- Full arithmetic equivalence with the canonical reverse provider. -/
theorem CX_GRC_IFF_ALL_ODD_IRRATIONAL
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    CX_GRC A ↔ AllOddIrrational :=
  grc_iff_all_odd A D hGR

end BKQ.RHRamanujan.Literature

#print axioms BKQ.RHRamanujan.Literature.CX_GRC_AND_CX_RH_IMPLY_BKQRH
#print axioms BKQ.RHRamanujan.Literature.BKQRH_IMPLIES_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.Literature.CX_GRC_AND_CX_RH_IMPLY_BKQRH_AND_ALL_ODD
#print axioms BKQ.RHRamanujan.Literature.CX_GRC_AND_CX_RH_IFF_BKQRH
#print axioms BKQ.RHRamanujan.Literature.CX_GRC_IMPLIES_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.Literature.CX_GRC_IFF_ALL_ODD_IRRATIONAL
