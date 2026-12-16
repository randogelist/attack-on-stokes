import BKQRH_OZDI.GARH.Projections

set_option autoImplicit false
noncomputable section

namespace BKQRH_OZDI.GARH

open BKQRH_OZDI.FourierCertificate

theorem GARH_implies_OZDI
    (A : BKQ.RHRamanujan.Literature.AutomorphicGRCInterface)
    (hGARH : CX_GARH A) :
    OZDI.Statement := by
  obtain ⟨_hGR,hBK⟩ := GARH_implies_local_components A hGARH
  have hFourier : CX_FINITE_FOURIER :=
    GARH_implies_FiniteFourier A hGARH
  exact conditional_OZDI hBK hFourier

#print axioms GARH_implies_OZDI

end BKQRH_OZDI.GARH
