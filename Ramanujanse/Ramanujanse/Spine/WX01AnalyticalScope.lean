import Ramanujanse.Spine.AN02Calibration
import Mathlib.Tactic.NormNum

/-!
WX01-AN: strict scope reduction, not a proof of the open exclusion.
All statements use the literal calibrated terminal production index.

The synthetic nonempty rank-two RSFamily below is used only to test
the logical strength of unrestricted quantification over RSFamily.
It is not an actual automorphic-family realization and must never be
used to replace the frozen arithmetic input of the primary goal.
-/

set_option autoImplicit false

open RamanujansPackage MethbokeAddon.EhrenfestObstruction
open LanglandsAssembly.PoissonLelongTopLevel
open scoped ENNReal

namespace Ramanujanse
noncomputable section

/-- Exact calibrated normal form, without an additional PDE premise. -/
theorem WX01_AN_EXCLUSION_NORMAL_FORM (F : RSFamily) :
    AnalyticalExclusion F ↔
      (¬ RAMANUJAN_1_4 F ∨ StoppedCommutatorBound 1) := by
  classical
  rw [ANALYTICAL_EXCLUSION_IFF_RAMANUJAN_TO_SSCB F SMOOTH_SLAB_CALIBRATION]
  constructor
  · intro h
    by_cases hR : RAMANUJAN_1_4 F
    · exact Or.inr (h hR)
    · exact Or.inl hR
  · intro h hR
    rcases h with hnot | hS
    · exact (hnot hR).elim
    · exact hS

/-- For any class of represented families, the exact universal exclusion
reduces to the existence of a zero-defect family implying unit SSCB.
The class may consist of a single actual full-family realization;
no existence or coverage assertion is introduced here. -/
theorem WX01_AN_CLASS_SCOPE_IFF
    (Admissible : RSFamily → Prop) :
    (∀ F : RSFamily, Admissible F → AnalyticalExclusion F) ↔
      ((∃ F : RSFamily, Admissible F ∧ RAMANUJAN_1_4 F) →
        StoppedCommutatorBound 1) := by
  constructor
  · intro h hExists
    obtain ⟨F, hF, hR⟩ := hExists
    exact RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB_CALIBRATED F
      (h F hF) hR
  · intro h F hF
    apply (ANALYTICAL_EXCLUSION_IFF_RAMANUJAN_TO_SSCB F
      SMOOTH_SLAB_CALIBRATION).mpr
    intro hR
    exact h ⟨F, hF, hR⟩

theorem WX01_AN_CLASS_SCOPE_COLLAPSE
    (Admissible : RSFamily → Prop)
    (hKnown : ∃ F : RSFamily, Admissible F ∧ RAMANUJAN_1_4 F) :
    (∀ F : RSFamily, Admissible F → AnalyticalExclusion F) ↔
      StoppedCommutatorBound 1 := by
  rw [WX01_AN_CLASS_SCOPE_IFF Admissible]
  exact ⟨fun h => h hKnown, fun h _ => h⟩

/-- An arithmetic-side diagnostic fixture, not a genuine RS L-function.
Rank two, a nonempty representation and place, prime residue 2, and
two unit Satake parameters. RSFamily has no actual-family coverage
or analytic L-function identification field. -/
def wx01DiagnosticSatake : SatakeDatum where
  rank := 2
  rank_pos := by norm_num
  q := 2
  q_gt_one := by norm_num
  alpha := fun _ => 1
  alpha_ne_zero := by
    intro j
    exact one_ne_zero

def wx01DiagnosticData : RSData where
  L := fun _ => 1
  coeff := fun _ => 0
  conductor := 1
  conductor_pos := by norm_num
  gammaRank := 0
  gammaShift := fun j => Fin.elim0 j

def wx01DiagnosticFamily : RSFamily where
  Representation := Unit
  datum := fun _ => wx01DiagnosticData
  Place := fun _ => Unit
  prime := fun _ _ => 2
  prime_isPrime := by
    intro pi v
    exact Nat.prime_two
  satake := fun _ _ => wx01DiagnosticSatake
  residue_eq := by
    intro pi v
    rfl

theorem WX01_AN_DIAGNOSTIC_NONEMPTY :
    ∃ (pi : wx01DiagnosticFamily.Representation)
      (v : wx01DiagnosticFamily.Place pi),
      (wx01DiagnosticFamily.satake pi v).rank = 2 := by
  exact ⟨(), (), rfl⟩

theorem WX01_AN_DIAGNOSTIC_RAMANUJAN :
    RAMANUJAN_1_4 wx01DiagnosticFamily := by
  intro pi v j
  change ‖(1 : ℂ)‖ ≤ Real.exp (Real.log (2 : ℝ) / 4)
  have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  calc
    ‖(1 : ℂ)‖ = Real.exp 0 := by simp
    _ ≤ Real.exp (Real.log (2 : ℝ) / 4) :=
      Real.exp_le_exp.mpr (div_nonneg hlog (by norm_num))

theorem WX01_AN_DIAGNOSTIC_ZERO_DEFECT :
    arithmeticDefect wx01DiagnosticFamily = 0 :=
  (ARITHMETIC_DEFECT_ZERO_IFF_RAMANUJAN wx01DiagnosticFamily).mpr
    WX01_AN_DIAGNOSTIC_RAMANUJAN

/-- The unrestricted record-level root is exactly as strong as an
unconditional unit stopped bound. The diagnostic is not arithmetic
supply for the intended actual full-family theorem. -/
theorem WX01_AN_UNIVERSAL_IFF_UNIT_STOPPED :
    (∀ F : RSFamily, AnalyticalExclusion F) ↔
      StoppedCommutatorBound 1 := by
  constructor
  · intro h
    exact RAMANUJAN_ANALYTICAL_EXCLUSION_TO_SSCB_CALIBRATED
      wx01DiagnosticFamily (h wx01DiagnosticFamily)
      WX01_AN_DIAGNOSTIC_RAMANUJAN
  · intro h F
    exact (WX01_AN_EXCLUSION_NORMAL_FORM F).mpr (Or.inr h)

/-- The regularity alternative is exact for each fixed represented
family. It does not decide either of the open global questions. -/
theorem WX01_AN_UNDER_UNIT_REGULARITY
    (F : RSFamily) (hNSE : NSE_B 1) :
    AnalyticalExclusion F ↔ ¬ RAMANUJAN_1_4 F := by
  rw [WX01_AN_EXCLUSION_NORMAL_FORM]
  constructor
  · intro h
    rcases h with hn | hs
    · exact hn
    · exact ((EHRENFEST_OBSTRUCTION 1 unitViscosity_pos hs) hNSE).elim
  · exact Or.inl

theorem WX01_AN_UNIVERSAL_REFUTES_UNIT_REGULARITY :
    (∀ F : RSFamily, AnalyticalExclusion F) → ¬ NSE_B 1 := by
  intro h
  exact EHRENFEST_OBSTRUCTION 1 unitViscosity_pos
    (WX01_AN_UNIVERSAL_IFF_UNIT_STOPPED.mp h)

end
end Ramanujanse
