import RamanujansPackage.Spine.AX01_AHVRPNT_RS_Data
import Ramanujanse.Spine.WeightedBarrier

/-!
Conditional formal closure only. The existing arithmetic input is
parameterized by RSFamily; its identification with the actual automorphic
universe is not proved here. WX01 is an explicit hypothesis, not an axiom
or an independently constructed provider.
-/

set_option autoImplicit false

open RamanujansPackage MethbokeAddon.EhrenfestObstruction

namespace Ramanujanse

noncomputable section

/-- The single remaining construction, presented as a sufficient weighted
native barrier interface rather than a postulated stopped witness. -/
def NativeBarrierProvider (F : RSFamily) : Prop :=
  RAMANUJAN_1_4 F →
    ∃ a : SmoothDatum, ∃ gamma : ℝ,
      0 < gamma ∧ FixedLevelWeightedBarrier a gamma

theorem RAMANUJAN_TO_UNIT_STRONG_COMMUTATOR_BOUND_CONDITIONAL
    (F : RSFamily) (hWX01 : NativeBarrierProvider F) :
    RAMANUJAN_1_4 F → StoppedCommutatorBound 1 := by
  intro hR14
  obtain ⟨a, gamma, hg, hb⟩ := hWX01 hR14
  exact UNIT_STOPPED_OF_WEIGHTED_BARRIER a gamma hg hb

/-- The requested primary conclusion, with the exact open provider visible. -/
theorem RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_CONDITIONAL
    (F : RSFamily) (hWX01 : NativeBarrierProvider F) :
    RAMANUJAN_1_4 F →
      ∃ ν : ℝ, 0 < ν ∧ StoppedCommutatorBound ν := by
  intro hR14
  exact ⟨1, unitViscosity_pos,
    RAMANUJAN_TO_UNIT_STRONG_COMMUTATOR_BOUND_CONDITIONAL F hWX01 hR14⟩

/-- Downstream corollary from the historical receiving theorem, not from
the historical selected NSE obstruction axiom. -/
theorem RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_CONDITIONAL
    (F : RSFamily) (hWX01 : NativeBarrierProvider F) :
    RAMANUJAN_1_4 F → ¬ (∀ ν : ℝ, 0 < ν → NSE_B ν) := by
  intro hR14 hNSE
  have hStopped :=
    RAMANUJAN_TO_UNIT_STRONG_COMMUTATOR_BOUND_CONDITIONAL F hWX01 hR14
  exact (EHRENFEST_OBSTRUCTION 1 unitViscosity_pos hStopped)
    (hNSE 1 unitViscosity_pos)

end
end Ramanujanse
