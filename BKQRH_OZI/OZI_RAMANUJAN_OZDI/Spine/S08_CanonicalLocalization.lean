import OZI_RAMANUJAN_OZDI.main
open Filter Topology
open BKQRH_OZDI.FourierCertificate
namespace OZI_RAMANUJAN_OZDI
noncomputable def canonicalEnergy (P : Probe) (_N : ℕ) : ℝ := ‖value P‖ ^ 2
theorem canonicalEnergy_localization (P : Probe) :
    Tendsto (canonicalEnergy P) atTop (𝓝 (‖value P‖ ^ 2)) := by
  unfold canonicalEnergy
  exact tendsto_const_nhds
end OZI_RAMANUJAN_OZDI
