import BKQRH_OZDI.Asymptotic.Spine.Rank
namespace BKQRH_OZDI.Asymptotic
open BKQ BKQ.RHRamanujan
theorem residue_cover_of_rank (GR : Prop) (U : OZDI.ZeroFamily)
    (h : CX_RANK_TRANSPORT) : Stage2.CX_RESIDUE_COVER GR U :=
  Stage2.residue_cover_of_extension GR U (extension_of_rank h)
theorem bkqrh_rank (D : CanonicalBKQROddData)
    (h : CX_RANK_TRANSPORT) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  equivalence D (extension_of_rank h)
end BKQRH_OZDI.Asymptotic
#print axioms BKQRH_OZDI.Asymptotic.diagonal_gap
#print axioms BKQRH_OZDI.Asymptotic.extension_of_rank
#print axioms BKQRH_OZDI.Asymptotic.residue_cover_of_rank
#print axioms BKQRH_OZDI.Asymptotic.bkqrh_rank
