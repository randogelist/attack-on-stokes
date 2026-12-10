import Ramanujanse.Spine.AnalyticalTerminal
import RamanujansPackage.Spine.AX01_AHVRPNT_RS_Data
import Mathlib.Data.ENNReal.Real

/-!
Analytical defect-exclusion junction. Extended nonnegative reals handle
empty and unbounded suprema. Actual-family realization remains explicit:
the arithmetic hypothesis is the existing parameterized RSFamily.
-/

set_option autoImplicit false

open Set RamanujansPackage MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

namespace Ramanujanse

noncomputable section

def arithmeticDefectValues (F : RSFamily) : Set ℝ≥0∞ :=
  {r | ∃ (pi : F.Representation) (v : F.Place pi)
      (j : Fin (F.satake pi v).rank),
      r = ENNReal.ofReal
        (Real.log ‖(F.satake pi v).alpha j‖ /
          Real.log (F.satake pi v).q - 1 / 4)}

def arithmeticDefect (F : RSFamily) : ℝ≥0∞ :=
  sSup (arithmeticDefectValues F)

/-- Supremum of positive eventual terminal lower rates. This is the
positive-part terminal liminf supremum in tail-bound normal form. -/
def terminalRateValues : Set ℝ≥0∞ :=
  {r | ∃ delta : ℝ, r = ENNReal.ofReal delta ∧ TerminalLowerRate delta}

def terminalProductionIndex : ℝ≥0∞ := sSup terminalRateValues

theorem ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN (F : RSFamily) :
    arithmeticDefect F = 0 ↔ RAMANUJAN_1_4 F := by
  constructor
  · intro hzero pi v j
    have hr : 0 < ‖(F.satake pi v).alpha j‖ :=
      norm_pos_iff.mpr ((F.satake pi v).alpha_ne_zero j)
    have hq : 0 < Real.log (F.satake pi v).q :=
      Real.log_pos (F.satake pi v).q_gt_one
    let x : ℝ := Real.log ‖(F.satake pi v).alpha j‖ /
      Real.log (F.satake pi v).q - 1 / 4
    have hx : ENNReal.ofReal x ≤ arithmeticDefect F := by
      unfold arithmeticDefect
      apply le_sSup
      exact ⟨pi, v, j, rfl⟩
    rw [hzero] at hx
    have hx0 : x ≤ 0 := ENNReal.ofReal_eq_zero.mp
      (le_antisymm hx (zero_le _))
    have hratio : Real.log ‖(F.satake pi v).alpha j‖ /
        Real.log (F.satake pi v).q ≤ 1 / 4 := by
      dsimp [x] at hx0
      linarith
    have hlog := (div_le_iff₀ hq).mp hratio
    calc
      ‖(F.satake pi v).alpha j‖ =
          Real.exp (Real.log ‖(F.satake pi v).alpha j‖) :=
        (Real.exp_log hr).symm
      _ ≤ Real.exp (Real.log (F.satake pi v).q / 4) :=
        Real.exp_le_exp.mpr (by linarith)
  · intro hR
    apply le_antisymm
    · unfold arithmeticDefect
      apply sSup_le
      rintro r ⟨pi, v, j, rfl⟩
      have hr : 0 < ‖(F.satake pi v).alpha j‖ :=
        norm_pos_iff.mpr ((F.satake pi v).alpha_ne_zero j)
      have hq : 0 < Real.log (F.satake pi v).q :=
        Real.log_pos (F.satake pi v).q_gt_one
      have hlog := Real.log_le_log hr (hR pi v j)
      rw [Real.log_exp] at hlog
      have hratio : Real.log ‖(F.satake pi v).alpha j‖ /
          Real.log (F.satake pi v).q ≤ 1 / 4 :=
        (div_le_iff₀ hq).mpr (by linarith)
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hratio))
    · exact zero_le _

theorem TERMINAL_INDEX_POS_IFF_RATE :
    0 < terminalProductionIndex ↔ ∃ delta : ℝ, TerminalLowerRate delta := by
  constructor
  · intro h
    by_contra hn
    have hzero : terminalProductionIndex ≤ 0 := by
      unfold terminalProductionIndex
      apply sSup_le
      intro r hr
      obtain ⟨delta, _, hd⟩ := hr
      exact (hn ⟨delta, hd⟩).elim
    exact (not_le_of_gt h) hzero
  · rintro ⟨delta, hd⟩
    have hle : ENNReal.ofReal delta ≤ terminalProductionIndex := by
      unfold terminalProductionIndex
      apply le_sSup
      exact ⟨delta, rfl, hd⟩
    exact (ENNReal.ofReal_pos.mpr hd.1).trans_le hle

theorem TERMINAL_INDEX_POS_IFF_UNIT_STOPPED
    (cal : SmoothSlabCalibration) :
    0 < terminalProductionIndex ↔ StoppedCommutatorBound 1 :=
  TERMINAL_INDEX_POS_IFF_RATE.trans (TERMINAL_RATE_IFF_UNIT_STOPPED cal)

/-- Revised WX01: exclusion of simultaneous zero arithmetic and physical
defects. Open proposition, not a declared axiom. -/
def AnalyticalExclusion (F : RSFamily) : Prop :=
  0 < arithmeticDefect F + terminalProductionIndex

theorem RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB
    (F : RSFamily) (cal : SmoothSlabCalibration)
    (hExcl : AnalyticalExclusion F) :
    RAMANUJAN_1_4 F → StoppedCommutatorBound 1 := by
  intro hR
  have hz := (ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN F).mpr hR
  have hp : 0 < terminalProductionIndex := by
    simpa only [AnalyticalExclusion, hz, zero_add] using hExcl
  exact (TERMINAL_INDEX_POS_IFF_UNIT_STOPPED cal).mp hp

/-- Under calibration, scalar exclusion is exactly equivalent to the
desired implication. It is not claimed to be a proved strict weakening. -/
theorem ANALYTICAL_EXCLUSION_IFF_RAMANUJAN_TO_SSCB
    (F : RSFamily) (cal : SmoothSlabCalibration) :
    AnalyticalExclusion F ↔
      (RAMANUJAN_1_4 F → StoppedCommutatorBound 1) := by
  constructor
  · exact RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB F cal
  · intro h
    unfold AnalyticalExclusion
    by_cases hz : arithmeticDefect F = 0
    · have hR := (ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN F).mp hz
      have hp := (TERMINAL_INDEX_POS_IFF_UNIT_STOPPED cal).mpr (h hR)
      simpa only [hz, zero_add] using hp
    · have hp : 0 < arithmeticDefect F :=
        lt_of_le_of_ne (zero_le _) (Ne.symm hz)
      exact hp.trans_le (calc
        arithmeticDefect F = arithmeticDefect F + 0 := (add_zero _).symm
        _ ≤ arithmeticDefect F + terminalProductionIndex :=
          add_le_add_left (zero_le terminalProductionIndex) _)

theorem RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND_ANALYTICAL_CONDITIONAL
    (F : RSFamily) (cal : SmoothSlabCalibration)
    (hExcl : AnalyticalExclusion F) :
    RAMANUJAN_1_4 F → ∃ nu : ℝ, 0 < nu ∧ StoppedCommutatorBound nu := by
  intro hR
  exact ⟨1, unitViscosity_pos,
    RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB F cal hExcl hR⟩

theorem RAMANUJAN_IMPLIES_NSE_OBSTRUCTION_ANALYTICAL_CONDITIONAL
    (F : RSFamily) (cal : SmoothSlabCalibration)
    (hExcl : AnalyticalExclusion F) :
    RAMANUJAN_1_4 F → ¬ (∀ nu : ℝ, 0 < nu → NSE_B nu) := by
  intro hR hNSE
  exact (EHRENFEST_OBSTRUCTION 1 unitViscosity_pos
    (RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB F cal hExcl hR))
    (hNSE 1 unitViscosity_pos)

end
end Ramanujanse
