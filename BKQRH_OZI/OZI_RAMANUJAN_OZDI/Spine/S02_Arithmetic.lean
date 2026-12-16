import OZI_RAMANUJAN_OZDI.Spine.S01_Definitions
/- Paper endpoints, not yet formalized:
 normalized FDSP2 Taylor readout; HVR Mangoldt convolution to analytic
 logarithmic derivative; minimal-degree relation; dominant prime response.
 External AX anchors: FDSP2_HYPERTRANSCENDENCE, FDSP2_HYPERTRANSCENDENCE_CHARACTER,
 FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_native,
 HVRNativeArithmeticZeta.mangoldt_mul_zeta_apply.
 Do not import Conjecturized axioms as proved theorems.
-/
namespace OZI_RAMANUJAN_OZDI
noncomputable def deletionJet (J : ℕ × ℕ → ℂ) (q L : ℂ) (k m : ℕ) : ℂ :=
  J (k,m) - q ^ (2*k+3) * ∑ j ∈ Finset.range (m+1),
    (Nat.choose m j : ℂ) * (-L)^j * J (k,m-j)
end OZI_RAMANUJAN_OZDI
