import OZI_RAMANUJAN_OZDI.Spine.S07_Conditional

namespace OZI_RAMANUJAN_OZDI
open BKQ BKQ.RHRamanujan.Literature
open BKQRH_OZDI.FourierCertificate
universe u v w

theorem OZI_RAMANUJAN_CONDITIONAL (A : AutomorphicGRCInterface.{u,v,w})
    (E : Probe → ℕ → ℝ) (hOZI : CX_OZI) (hGR : CX_GRC A)
    (hCollapse : CX_EnergyCollapse E)
    (hSep : CX_EnergySeparation A E) : OZDI.Statement :=
  conditional_energy_OZDI A E hOZI hGR hCollapse hSep

#print axioms OZI_RAMANUJAN_CONDITIONAL
end OZI_RAMANUJAN_OZDI
