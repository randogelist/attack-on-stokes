import CollatzDeltaOne.StrongestBound.Unconditional.Project
import CollatzDeltaOne.StrongestBound.Unconditional.ProjectInterval

/-!
Lean 4.33 work check for r7. Project.main proves positivity and the Monks
criterion in the native project. The two additional hypotheses for the
full conclusion are visible in main_of_inputs. The no-argument declaration
Unconditional.main is reserved for the full proof.
-/
namespace CollatzDeltaOne.StrongestBound.Unconditional
open Filter Topology
set_option autoImplicit false
set_option exponentiation.threshold 100000

theorem positiveRoot {δ : ℝ} (hd : HasDensity δ) :
    δ^2 * (1 - δ) = 0 ↔ δ = 1 := by
  have hp := Project.positive_of_density hd
  rw [mul_eq_zero, or_iff_right (pow_ne_zero 2 hp.ne'), sub_eq_zero, eq_comm]

/-- The Monks progression identifies the common limit of all progressions. -/
theorem progressions_of_common_limit {δ : ℝ} (hd : HasDensity δ)
    (ha : ∃ d : ℝ, AllProgressions d) : AllProgressions δ := by
  obtain ⟨d, h⟩ := ha
  have he : d = δ := tendsto_nhds_unique (h 3 2 (by decide)) (monks_limit hd)
  exact he ▸ h

theorem main_of_inputs (hi : IntervalBound (2^38053))
    (ha : ∃ d : ℝ, AllProgressions d) :
    ∃ δ : ℝ, HasDensity δ ∧ AllProgressions δ ∧ δ ≤ 1 ∧
      (3 : ℝ) / 2^38053 ≤ δ ∧
      (243322483044101087644460 : ℝ) / 10^14598 < δ ∧
      (1 : ℝ) / 2^48416 < δ := by
  obtain ⟨δ, hd, hu, _⟩ := Project.main
  exact ⟨δ, hd, progressions_of_common_limit hd ha, hu, transfer hi hd⟩

/-- The numerical Monks conclusion only needs the interval estimate. -/
theorem monks_of_interval (hi : IntervalBound (2^38053)) :
    ∃ δ : ℝ, HasDensity δ ∧ (3 : ℝ) / 2^38053 ≤ δ ∧
      Tendsto (fun n : ℕ => (apCount 3 2 n : ℝ) / n) atTop (𝓝 δ) ∧
      Tendsto defect atTop (𝓝 (δ^2 * (1-δ))) ∧
      (Tendsto defect atTop (𝓝 0) ↔ δ = 1) := by
  obtain ⟨δ, hd, _, _, _, hm, hf, hz⟩ := Project.main
  exact ⟨δ, hd, r7_floor hi hd, hm, hf, hz⟩

#print axioms Project.main
#print axioms positiveRoot
#print axioms Project.of_fast_count
#print axioms monks_of_interval
#print axioms main_of_inputs

end CollatzDeltaOne.StrongestBound.Unconditional
