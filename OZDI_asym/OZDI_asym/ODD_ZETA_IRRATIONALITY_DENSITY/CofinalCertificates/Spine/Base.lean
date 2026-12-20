import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.MellinLimit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Identification
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Threshold

/-! # Exact base energy and the single-order criterion -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

/-- (107) by polynomial approximation, with identification on 0 < r < 1. -/
theorem exact_base_energy : BaseEnergy exactMass := by
  obtain ⟨p, hp⟩ := exists_polyApprox
  exact baseEnergy_of_real_limits p (poly_cauchy p hp) (poly_energy p hp) (profile_limit p hp)

/-- (108) has a strict threshold at each order. -/
theorem at_iff (K : ℕ) : CertificateAt K ↔ hardyDefect < tolerance K :=
  certificateAt_iff exact_base_energy K

theorem cofinal_iff_zero : CofinalCertificates ↔ hardyDefect = 0 :=
  ⟨fun h => (certificates_iff.mp h).2, certificates_of_energy_zero exact_base_energy⟩

theorem cofinal_iff_prefixes : CofinalCertificates ↔ SmallPrefixes :=
  certificates_iff_prefixes exact_base_energy

theorem six_of_enclosures
    (hp : 12329689151 / 10000000000 ≤ basePrefix 1024)
    (hu : upperMass 1024 ≤ 12613118874 / 10000000000)
    (hr : trialSixPrefix ≤ 969277214 / 10000000000)
    {K : ℕ} (hK : K ≤ 6) : CertificateAt K :=
  certificateAt_le_six hp hu hr ((exact_base_energy.bound 1024).trans
    (exactMass_le_upperMass 1024)) hK

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
