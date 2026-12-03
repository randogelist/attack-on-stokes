/-! Trace equality as a quotient of representatives, over arbitrary Lean types. -/

namespace AttackOnStokes

universe u v

/-- Two representatives describe one class exactly when their traces agree. -/
def GGHReadoutSetoid {W : Type u} {D : Type v} (readout : W → D) : Setoid W where
  r x y := readout x = readout y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def gghQuotientReadout {W : Type u} {D : Type v} (readout : W → D) :
    Quotient (GGHReadoutSetoid readout) → D :=
  Quotient.lift readout (fun _ _ h => h)

theorem gghQuotientReadout_injective {W : Type u} {D : Type v} (readout : W → D) :
    Function.Injective (gghQuotientReadout readout) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound h

theorem gghQuotientReadout_surjective {W : Type u} {D : Type v} {readout : W → D}
    (onto : Function.Surjective readout) : Function.Surjective (gghQuotientReadout readout) := by
  intro d
  obtain ⟨w, hw⟩ := onto d
  exact ⟨Quotient.mk (GGHReadoutSetoid readout) w, hw⟩

end AttackOnStokes
