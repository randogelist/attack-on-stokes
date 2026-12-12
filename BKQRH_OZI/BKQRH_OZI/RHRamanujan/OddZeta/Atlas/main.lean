import BKQRH_OZI.RHRamanujan.OddZeta.Atlas.Spine.Equivalences

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan

/-- Public arithmetic equivalence between Fourier OZI and literal odd-zeta
irrationality. -/
theorem OZI_IFF_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    OZI ↔ AllOddIrrational :=
  Atlas.ozi_iff_all_odd_irrational D

/-- Public conjunction equivalence: RH plus Ramanujan versus RH plus OZI. -/
theorem RH_AND_RAMANUJAN_IFF_RH_AND_OZI
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData) ↔
      (RHZeta ∧ OZI) :=
  Atlas.rh_and_ramanujan_iff_rh_and_ozi D

/-- Public conjunction equivalence: RH plus Ramanujan versus RH plus literal
universal odd-zeta irrationality. -/
theorem RH_AND_RAMANUJAN_IFF_RH_AND_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData) ↔
      (RHZeta ∧ AllOddIrrational) :=
  Atlas.rh_and_ramanujan_iff_rh_and_all_odd D

/-- Public conjunction equivalence: RH plus OZI versus RH plus literal
universal odd-zeta irrationality. -/
theorem RH_AND_OZI_IFF_RH_AND_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    (RHZeta ∧ OZI) ↔ (RHZeta ∧ AllOddIrrational) :=
  Atlas.rh_and_ozi_iff_rh_and_all_odd D

/-- A BKQRH witness yields RH, rank-one Ramanujan, OZI and literal all-odd
irrationality simultaneously. -/
theorem BKQRH_COMPONENTS
    (D : CanonicalBKQROddData) :
    CX_BKQRH →
      RHZeta ∧ RAM_BKQR D.toCanonicalBKQRData ∧
        OZI ∧ AllOddIrrational :=
  Atlas.bkqrh_implies_all_components D

/-- On the RH fiber, BKQRH is equivalent to rank-one Ramanujan. -/
theorem BKQRH_IFF_RAMANUJAN_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ RAM_BKQR D.toCanonicalBKQRData :=
  Atlas.bkqrh_iff_ramanujan_on_rh D hRH

/-- On the RH fiber, BKQRH is equivalent to OZI. -/
theorem BKQRH_IFF_OZI_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ OZI :=
  Atlas.bkqrh_iff_ozi_on_rh D hRH

/-- On the RH fiber, BKQRH is equivalent to literal universal odd-zeta
irrationality. -/
theorem BKQRH_IFF_ALL_ODD_IRRATIONAL_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    CX_BKQRH ↔ AllOddIrrational :=
  Atlas.bkqrh_iff_all_odd_on_rh D hRH

/-- On the Ramanujan fiber, BKQRH is equivalent to RH. -/
theorem BKQRH_IFF_RH_UNDER_RAMANUJAN
    (D : CanonicalBKQROddData)
    (hRam : RAM_BKQR D.toCanonicalBKQRData) :
    CX_BKQRH ↔ RHZeta :=
  Atlas.bkqrh_iff_rh_on_ramanujan D hRam

/-- On the OZI fiber, BKQRH is equivalent to RH. -/
theorem BKQRH_IFF_RH_UNDER_OZI
    (D : CanonicalBKQROddData) (hOZI : OZI) :
    CX_BKQRH ↔ RHZeta :=
  Atlas.bkqrh_iff_rh_on_ozi D hOZI

/-- On the literal all-odd fiber, BKQRH is equivalent to RH. -/
theorem BKQRH_IFF_RH_UNDER_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) (hOdd : AllOddIrrational) :
    CX_BKQRH ↔ RHZeta :=
  Atlas.bkqrh_iff_rh_on_all_odd D hOdd

/-- Global failure decomposition against RH and Ramanujan. -/
theorem NOT_BKQRH_IFF_NOT_RH_OR_NOT_RAMANUJAN
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔
      (¬ RHZeta) ∨ (¬ RAM_BKQR D.toCanonicalBKQRData) :=
  Atlas.not_bkqrh_iff_not_rh_or_not_ramanujan D

/-- Global failure decomposition against RH and OZI. -/
theorem NOT_BKQRH_IFF_NOT_RH_OR_NOT_OZI
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔ (¬ RHZeta) ∨ (¬ OZI) :=
  Atlas.not_bkqrh_iff_not_rh_or_not_ozi D

/-- Global failure decomposition against RH and literal universal odd-zeta
irrationality. -/
theorem NOT_BKQRH_IFF_NOT_RH_OR_NOT_ALL_ODD_IRRATIONAL
    (D : CanonicalBKQROddData) :
    (¬ CX_BKQRH) ↔ (¬ RHZeta) ∨ (¬ AllOddIrrational) :=
  Atlas.not_bkqrh_iff_not_rh_or_not_all_odd D

/-- Under RH, failure of BKQRH is equivalent to failure of Ramanujan. -/
theorem NOT_BKQRH_IFF_NOT_RAMANUJAN_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ RAM_BKQR D.toCanonicalBKQRData) :=
  Atlas.not_bkqrh_iff_not_ramanujan_on_rh D hRH

/-- Under RH, failure of BKQRH is equivalent to failure of OZI. -/
theorem NOT_BKQRH_IFF_NOT_OZI_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ OZI) :=
  Atlas.not_bkqrh_iff_not_ozi_on_rh D hRH

/-- Under RH, failure of BKQRH is equivalent to failure of literal universal
odd-zeta irrationality. -/
theorem NOT_BKQRH_IFF_NOT_ALL_ODD_IRRATIONAL_UNDER_RH
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    (¬ CX_BKQRH) ↔ (¬ AllOddIrrational) :=
  Atlas.not_bkqrh_iff_not_all_odd_on_rh D hRH

/-- Public reusable global equivalence atlas. -/
theorem CANONICAL_BKQR_EQUIVALENCE_ATLAS
    (D : CanonicalBKQROddData) :
    Atlas.CanonicalBKQREquivalenceAtlas D :=
  Atlas.canonical_bkqr_equivalence_atlas D

/-- Public reusable atlas on an explicitly supplied RH fiber. -/
theorem BKQRH_RH_FIBER_EQUIVALENCE_ATLAS
    (D : CanonicalBKQROddData) (hRH : RHZeta) :
    Atlas.BKQRRHFiberAtlas D :=
  Atlas.rh_fiber_equivalence_atlas D hRH

end BKQ.RHRamanujan

#print axioms BKQ.RHRamanujan.OZI_IFF_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.RH_AND_RAMANUJAN_IFF_RH_AND_OZI
#print axioms BKQ.RHRamanujan.RH_AND_RAMANUJAN_IFF_RH_AND_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.RH_AND_OZI_IFF_RH_AND_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.BKQRH_COMPONENTS
#print axioms BKQ.RHRamanujan.BKQRH_IFF_RAMANUJAN_UNDER_RH
#print axioms BKQ.RHRamanujan.BKQRH_IFF_OZI_UNDER_RH
#print axioms BKQ.RHRamanujan.BKQRH_IFF_ALL_ODD_IRRATIONAL_UNDER_RH
#print axioms BKQ.RHRamanujan.BKQRH_IFF_RH_UNDER_RAMANUJAN
#print axioms BKQ.RHRamanujan.BKQRH_IFF_RH_UNDER_OZI
#print axioms BKQ.RHRamanujan.BKQRH_IFF_RH_UNDER_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_RH_OR_NOT_RAMANUJAN
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_RH_OR_NOT_OZI
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_RH_OR_NOT_ALL_ODD_IRRATIONAL
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_RAMANUJAN_UNDER_RH
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_OZI_UNDER_RH
#print axioms BKQ.RHRamanujan.NOT_BKQRH_IFF_NOT_ALL_ODD_IRRATIONAL_UNDER_RH
#print axioms BKQ.RHRamanujan.CANONICAL_BKQR_EQUIVALENCE_ATLAS
#print axioms BKQ.RHRamanujan.BKQRH_RH_FIBER_EQUIVALENCE_ATLAS
