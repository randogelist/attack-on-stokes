import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Schedule
import CollatzDeltaOne.Positive.Trimmed.main

/-!
This is the only module in the schedule argument that imports the
strict-positivity candidate. The equivalence can be checked separately.
-/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
open Filter Topology
set_option autoImplicit false

theorem main :
    ∃ c : ℕ, 0 < c ∧ Counts c ∧
      (∃ σ τ : ℕ → ℕ, Schedules c σ τ) ∧
      ∃! δ : ℝ, 0 < δ ∧ 1 / (c : ℝ) ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  have hp := CollatzDeltaOne.Positive.Trimmed.main
  obtain ⟨c,hc,hh⟩ := positive_iff_counts.mp hp
  obtain ⟨δ,hd,hu,ht⟩ := hp
  have ht' : Tendsto share atTop (𝓝 δ) := ht
  refine ⟨c,hc,hh,(schedules_iff c).mp hh,δ,
    ⟨hd,lower_of_counts hc hh ht',hu,ht'⟩,?_⟩
  intro b hb
  exact tendsto_nhds_unique hb.2.2.2 ht'

#print axioms CollatzDeltaOne.Positive.Trimmed.main
#print axioms main
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
