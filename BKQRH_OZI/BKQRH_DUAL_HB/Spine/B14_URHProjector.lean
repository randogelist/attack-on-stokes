import BKQRH_DUAL_HB.Spine.B13_FullURH_Master

namespace BKQRHDualHB

theorem urh_restrict
    (A B : OZDI.ZeroFamily → Prop)
    (hAB : ∀ U, B U → A U)
    (hA : FullURH A) : FullURH B :=
  fun U hB => hA U (hAB U hB)

def OZDIExtended (A : OZDI.ZeroFamily → Prop) :
    OZDI.ZeroFamily → Prop :=
  fun U => A U ∨ U = kernelFamily

theorem extended_urh_iff (A : OZDI.ZeroFamily → Prop) :
    FullURH (OZDIExtended A) ↔ FullURH A ∧ OZDI.Statement := by
  constructor
  · intro h
    exact ⟨fun U hu => h U (Or.inl hu),
      kernel_urh_to_ozdi (h kernelFamily (Or.inr rfl))⟩
  · rintro ⟨hA, hO⟩ U (hU | hU)
    · exact hA U hU
    · subst U
      exact kernel_urh_of_ozdi hO

theorem extended_projector (A : OZDI.ZeroFamily → Prop)
    (h : FullURH (OZDIExtended A)) : OZDI.Statement :=
  (extended_urh_iff A).mp h |>.2

theorem extension_conservative_iff (A : OZDI.ZeroFamily → Prop) :
    (FullURH A → FullURH (OZDIExtended A)) ↔
    (FullURH A → OZDI.Statement) := by
  constructor
  · intro h hA
    exact extended_projector A (h hA)
  · intro h hA
    exact (extended_urh_iff A).mpr ⟨hA, h hA⟩

end BKQRHDualHB
#print axioms BKQRHDualHB.extended_urh_iff
#print axioms BKQRHDualHB.extension_conservative_iff
