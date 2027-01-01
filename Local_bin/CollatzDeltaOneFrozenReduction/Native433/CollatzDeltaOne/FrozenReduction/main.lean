import CollatzDeltaOne.FrozenReduction.Spine.Discharged
import CollatzDeltaOne.FrozenReduction.Spine.Progressions

/-! Ordinary density and the common density on every fixed progression.
The AP proof and the finite witness are independent of the proof of main. -/
namespace CollatzDeltaOne.FrozenReduction
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem finite_witness : FIN := cited_FIN

theorem strengthened :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,hd,hl,hu⟩ := ordinary_floor
  exact ⟨δ,hd,progressions_of_density hd,hl,hu⟩

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧
      (1 : ℝ) / 2^52860 < (5105969167145296222076024 : ℝ) / 10^15937 ∧
      (5105969167145296222076024 : ℝ) / 10^15937 < δ ∧ δ ≤ 1 :=
  frozen_density

#print axioms CollatzDeltaOne.FrozenReduction.finite_witness
#print axioms CollatzDeltaOne.FrozenReduction.strengthened
#print axioms CollatzDeltaOne.FrozenReduction.main
end CollatzDeltaOne.FrozenReduction
