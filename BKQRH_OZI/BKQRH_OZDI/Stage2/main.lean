import BKQRH_OZDI.Stage2.Spine.FixedCover
namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
theorem GR_URH_TO_EXTENSION (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U)
    (hc : CX_SPECTRAL_TRANSPORT GR U) :
    BKQRH_EXTENSION :=
  extension_of_transport GR U hg hu hc
theorem GR_URH_OZI_IFF_OZDI (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U)
    (hc : CX_SPECTRAL_TRANSPORT GR U) :
    AllOddIrrational ↔ OZDI.Statement :=
  OZI_IFF_OZDI (GR_URH_TO_EXTENSION GR U hg hu hc)
theorem GR_URH_BKQRH_IFF_RH_OZDI
    (D : CanonicalBKQROddData) (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U)
    (hc : CX_SPECTRAL_TRANSPORT GR U) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  equivalence D (GR_URH_TO_EXTENSION GR U hg hu hc)
end BKQRH_OZDI.Stage2
#print axioms BKQRH_OZDI.Stage2.GR_URH_TO_EXTENSION
#print axioms BKQRH_OZDI.Stage2.GR_URH_OZI_IFF_OZDI
#print axioms BKQRH_OZDI.Stage2.GR_URH_BKQRH_IFF_RH_OZDI

#print axioms BKQRH_OZDI.Stage2.transport_iff_extension
#print axioms BKQRH_OZDI.Stage2.bkqrh_to_extension_of_ozdi

#print axioms BKQRH_OZDI.Stage2.extension_of_residue_cover
#print axioms BKQRH_OZDI.Stage2.residue_cover_iff_extension


namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
theorem RESIDUE_COVER_STAGE2 (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_RESIDUE_COVER GR U) :
    BKQRH_EXTENSION ∧ (AllOddIrrational ↔ OZDI.Statement) := by
  have he := extension_of_residue_cover GR U hg hu hc
  exact ⟨he, OZI_IFF_OZDI he⟩
theorem RESIDUE_COVER_BKQRH (D : CanonicalBKQROddData)
    (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) (hc : CX_RESIDUE_COVER GR U) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  equivalence D (extension_of_residue_cover GR U hg hu hc)
end BKQRH_OZDI.Stage2
#print axioms BKQRH_OZDI.Stage2.RESIDUE_COVER_STAGE2
#print axioms BKQRH_OZDI.Stage2.RESIDUE_COVER_BKQRH

#print axioms BKQRH_OZDI.Stage2.fixed_cover_iff_residue_cover
#print axioms BKQRH_OZDI.Stage2.fixed_cover_stage2
