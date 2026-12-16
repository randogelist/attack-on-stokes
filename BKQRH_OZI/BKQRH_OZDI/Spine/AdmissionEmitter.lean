import BKQRH_OZDI.Spine.TwoCXAdmission

namespace BKQRH_OZDI.TwoCX
open FourierCertificate

noncomputable def energyPencil (a : ℂ) (E λ : ℝ) (s : ℂ) : ℂ :=
  (s - 1 / 2)^2 + ((λ * ‖a‖^2 - E : ℝ) : ℂ)

def HVRMembership {Θ : Type*} (GR : Prop)
    (L : Θ → ℂ → ℂ) (E : Probe → ℝ) : Prop :=
  GR → ∀ P : Probe, P ≠ 0 →
    ∃ (λ : ℝ) (θ : Θ), 0 < λ ∧
      L θ = energyPencil (value P) (E P) λ

theorem emit_HVR_ADMISSION {Θ : Type*} (GR : Prop)
    (L : Θ → ℂ → ℂ) (E : Probe → ℝ)
    (hPositive : ∀ P : Probe, P ≠ 0 → 0 < E P)
    (hMembership : HVRMembership GR L E) :
    CX_HVR_ADMISSION GR L := by
  intro hGR P hP hz
  obtain ⟨λ, θ, hλ, hθ⟩ := hMembership hGR P hP
  let r : ℝ := Real.sqrt (E P)
  have hr : 0 < r := Real.sqrt_pos.2 (hPositive P hP)
  have hr2 : r^2 = E P := Real.sq_sqrt (hPositive P hP).le
  refine ⟨θ, 1 / 2 + (r : ℂ), ?_, ?_⟩
  · rw [hθ]
    have hc : (r : ℂ)^2 = (E P : ℂ) := by exact_mod_cast hr2
    simp [energyPencil, hz]
    linear_combination hc
  · simp [Complex.add_re]
    linarith

theorem membership_OZDI {Θ : Type*} (GR : Prop)
    (L : Θ → ℂ → ℂ) (E : Probe → ℝ)
    (hGR : GR) (hRH : RH_HVR L)
    (hPositive : ∀ P : Probe, P ≠ 0 → 0 < E P)
    (hMembership : HVRMembership GR L E) :
    OZDI.Statement :=
  conditional_OZDI GR L hGR hRH
    (emit_HVR_ADMISSION GR L E hPositive hMembership)

end BKQRH_OZDI.TwoCX
#print axioms BKQRH_OZDI.TwoCX.emit_HVR_ADMISSION
#print axioms BKQRH_OZDI.TwoCX.membership_OZDI
