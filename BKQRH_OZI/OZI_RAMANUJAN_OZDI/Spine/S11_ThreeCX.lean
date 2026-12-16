import OZI_RAMANUJAN_OZDI.Spine.S10_Degree
namespace OZI_RAMANUJAN_OZDI
open BKQ BKQ.RHRamanujan.Literature
universe u v w
theorem conditional_threeCX_OZDI
    (A : AutomorphicGRCInterface.{u,v,w})
    (hOZI : CX_OZI) (hGR : CX_GRC A)
    (hSep : CX_EnergySeparation A canonicalEnergy) : OZDI.Statement :=
  conditional_localized_OZDI A canonicalEnergy hOZI hGR canonicalEnergy_localization hSep
#print axioms conditional_threeCX_OZDI
end OZI_RAMANUJAN_OZDI
