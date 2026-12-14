import BKQRH_OZI.RHRamanujan.Literature.Spine.Capstone

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Literature.Converse

universe u v w

/-- Reverse of the first master arrow. Uses the reverse half of CX_GR. -/
theorem bkqrh_to_grc_rh
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) (hGR : CX_GR A D) :
    CX_BKQRH → CX_GRC A ∧ CX_RH :=
  (grc_rh_iff_bkqrh A D hGR).mpr

/-- Reverse of the arithmetic arrow with the necessary RH input.
No GRC or CX_GR assumption is used in this arrow. -/
theorem rh_odd_to_bkqrh (D : CanonicalBKQROddData) :
    CX_RH ∧ AllOddIrrational → CX_BKQRH :=
  (rh_and_all_odd_irrational_iff_bkqrh D).mp

/-- The arithmetic converse for GRC alone. No RH premise. -/
theorem odd_to_grc
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    AllOddIrrational → CX_GRC A :=
  (grc_iff_all_odd A D hGR).mpr

/-- Compose the two reverse arrows, retaining their intermediate result. -/
theorem rh_odd_to_reverse_chain
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    CX_RH ∧ AllOddIrrational → CX_BKQRH ∧ (CX_GRC A ∧ CX_RH) := by
  intro h
  have hB := rh_odd_to_bkqrh D h
  exact ⟨hB, bkqrh_to_grc_rh A D.toCanonicalBKQRData hGR hB⟩

/-- Both literature inputs are equivalent to RH plus all odd irrationality
in the fixed conditional context. -/
theorem grc_rh_iff_rh_odd
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    (CX_GRC A ∧ CX_RH) ↔ (CX_RH ∧ AllOddIrrational) :=
  (grc_rh_iff_bkqrh A D.toCanonicalBKQRData hGR).trans
    (bkqrh_iff_rh_and_all_odd_irrational D)

/-- The unrestricted arithmetic-to-BKQRH converse reduces exactly to
deriving ordinary RH from universal odd-zeta irrationality. This is a
logical equivalence of open targets, not a proof of either target. -/
theorem odd_to_bkqrh_iff_odd_to_rh (D : CanonicalBKQROddData) :
    (AllOddIrrational → CX_BKQRH) ↔ (AllOddIrrational → CX_RH) := by
  constructor
  · intro h hOdd
    exact ((bkqrh_iff_rh_and_all_odd_irrational D).mp (h hOdd)).1
  · intro h hOdd
    exact rh_odd_to_bkqrh D ⟨h hOdd, hOdd⟩

/-- Same exact obstruction for the complete converse chain, with the
frozen CX_GR bridge retained as an explicit theorem argument. -/
theorem unrestricted_reverse_iff_odd_to_rh
    (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQROddData)
    (hGR : CX_GR A D.toCanonicalBKQRData) :
    (AllOddIrrational → CX_BKQRH ∧ (CX_GRC A ∧ CX_RH)) ↔
      (AllOddIrrational → CX_RH) := by
  constructor
  · intro h hOdd
    exact (h hOdd).2.2
  · intro h hOdd
    exact rh_odd_to_reverse_chain A D hGR ⟨h hOdd, hOdd⟩

end BKQ.RHRamanujan.Literature.Converse
