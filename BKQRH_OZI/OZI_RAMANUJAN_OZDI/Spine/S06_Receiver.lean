import OZI_RAMANUJAN_OZDI.Spine.S05_Ramanujan
namespace OZI_RAMANUJAN_OZDI
open BKQ BKQ.RHRamanujan.Literature
open BKQRH_OZDI.FourierCertificate
universe u v w
theorem ozdi_of_relationFree (hFree : RelationFree) : OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P-Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  exact hFree (P-Q) (sub_ne_zero.mpr hn) hz

theorem conditional_receiver (A : AutomorphicGRCInterface.{u,v,w})
    (hOZI : CX_OZI) (hGR : CX_GRC A) (hTransfer : ArithmeticTransfer A) :
    OZDI.Statement :=
  ozdi_of_relationFree (relationFree_of_transfer A hOZI hGR hTransfer)
end OZI_RAMANUJAN_OZDI
