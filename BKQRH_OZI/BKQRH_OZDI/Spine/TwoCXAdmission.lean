import BKQRH_OZDI.Spine.FourierCertificate

namespace BKQRH_OZDI.TwoCX
open FourierCertificate

def RHType (F : ℂ → ℂ) : Prop :=
  ∀ s, F s = 0 → s.re = 1 / 2

def RH_HVR {Θ : Type*} (L : Θ → ℂ → ℂ) : Prop :=
  ∀ θ, RHType (L θ)

-- Explicit unresolved admission, not a proved AX.
def CX_HVR_ADMISSION {Θ : Type*} (GR : Prop)
    (L : Θ → ℂ → ℂ) : Prop :=
  GR → ∀ P : Probe, P ≠ 0 → value P = 0 →
    ∃ θ s, L θ s = 0 ∧ s.re ≠ 1 / 2

theorem product_RH (F G : ℂ → ℂ)
    (hF : RHType F) (hG : RHType G) :
    RHType (fun s => F s * G s) := by
  intro s hs
  rcases mul_eq_zero.mp hs with h | h
  · exact hF s h
  · exact hG s h

theorem conditional_OZDI {Θ : Type*} (GR : Prop)
    (L : Θ → ℂ → ℂ) (hGR : GR) (hRH : RH_HVR L)
    (hAdmission : CX_HVR_ADMISSION GR L) :
    OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P - Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  obtain ⟨θ, s, hs, hoff⟩ :=
    hAdmission hGR (P - Q) (sub_ne_zero.mpr hn) hz
  exact hoff (hRH θ s hs)

end BKQRH_OZDI.TwoCX
#print axioms BKQRH_OZDI.TwoCX.conditional_OZDI
