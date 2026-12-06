import Mathlib
set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace LanglandsAssembly.GrandRHHVRPacketCellReadout

/-! Exact scalar packet definitions copied from GrandRHHVRPacketCellReadout.lean
at 2ee776e74c45f7ac65e15591e3def12dedebbdbd. No inhabitant of a mixed-conductor packet is admitted here. -/

abbrev HVRPacket := ℕ → ℕ → ℂ

def hvrPacketVariation (F : HVRPacket) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), ‖F d j‖

def HVRPacketSubexponential (F : HVRPacket) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ,
        hvrPacketVariation F d ≤ C * Real.exp (ε * (d : ℝ))

end LanglandsAssembly.GrandRHHVRPacketCellReadout
