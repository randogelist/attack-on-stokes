import HLChan.NativeCross.Spine.Finite

/-!
The project conjecture CX02 from §77, expressed using the finite signed
moment. Both names denote the same proposition. The estimate remains open.
-/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood

def CX_NATIVE_AHVRPNT_CROSS : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → ∀ B Y : ℕ,
        NativeCross.TestRange k X B Y →
          NativeCross.signedMoment k X B Y ≤
            C * (B : ℝ) ^ k * (X : ℝ) ^ ε

abbrev CX_native : Prop := CX_NATIVE_AHVRPNT_CROSS

end MasterPackage.HardyLittlewood

#check MasterPackage.HardyLittlewood.CX_NATIVE_AHVRPNT_CROSS
#check MasterPackage.HardyLittlewood.CX_native
