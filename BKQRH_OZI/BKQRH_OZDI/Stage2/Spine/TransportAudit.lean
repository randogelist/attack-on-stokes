import BKQRH_OZDI.Stage2.Spine.SpectralTransport
namespace BKQRH_OZDI.Stage2
open BKQ BKQ.RHRamanujan
theorem transport_of_extension (GR : Prop) (U : OZDI.ZeroFamily)
    (he : BKQRH_EXTENSION) : CX_SPECTRAL_TRANSPORT GR U := by
  intro _ ho hn
  exact False.elim (hn (he ho))
theorem transport_iff_extension (GR : Prop) (U : OZDI.ZeroFamily)
    (hg : GR) (hu : OZDI.URH U) :
    CX_SPECTRAL_TRANSPORT GR U ↔ BKQRH_EXTENSION :=
  ⟨extension_of_transport GR U hg hu, transport_of_extension GR U⟩
theorem bkqrh_to_extension_of_ozdi
    (D : CanonicalBKQROddData) (hb : CX_BKQRH) :
    BKQRH_EXTENSION ↔ OZDI.Statement := by
  constructor
  · intro he
    exact he ((BKQRH_IFF_RH_AND_ALL_ODD_IRRATIONAL D).mp hb).2
  · intro hs _
    exact hs
end BKQRH_OZDI.Stage2
