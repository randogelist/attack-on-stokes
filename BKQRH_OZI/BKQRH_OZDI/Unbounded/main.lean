import BKQRH_OZDI.Unbounded.Spine.ExponentGap
namespace BKQRH_OZDI.Unbounded
open BKQ BKQ.RHRamanujan
theorem residue_cover_of_unbounded (GR : Prop) (U : OZDI.ZeroFamily)
    (B : ℕ → Prop) (h : Supported B) (R : Resolution B)
    (ht : CX_INTEGER_TRANSPORT B R) :
    Stage2.CX_RESIDUE_COVER GR U :=
  Stage2.residue_cover_of_extension GR U (extension_of_transport B h R ht)
theorem bkqrh_unbounded (D : CanonicalBKQROddData)
    (B : ℕ → Prop) (h : Supported B) (R : Resolution B)
    (ht : CX_INTEGER_TRANSPORT B R) :
    CX_BKQRH ↔ RHZeta ∧ OZDI.Statement :=
  equivalence D (extension_of_transport B h R ht)
end BKQRH_OZDI.Unbounded
#print axioms BKQRH_OZDI.Unbounded.select
#print axioms BKQRH_OZDI.Unbounded.extension_of_transport
#print axioms BKQRH_OZDI.Unbounded.residue_cover_of_unbounded
#print axioms BKQRH_OZDI.Unbounded.bkqrh_unbounded
