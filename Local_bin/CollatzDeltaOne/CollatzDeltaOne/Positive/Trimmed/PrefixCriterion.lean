import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Test

/-!
The only density input for the reverse implication is the existence of
the ordinary prefix limit. There is no import of the positivity proof.
DensityCounts.count uses an exclusive endpoint, so Y starts use Y+1.
-/
namespace CollatzDeltaOne.Positive.Trimmed.Prefix
open Filter Topology
set_option autoImplicit false

/-- A single denominator works for every nonempty positive prefix. -/
theorem all_counts_of_positive (hpos : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY) :
    ∃ c : ℕ, 0 < c ∧ ∀ Y : ℕ, 0 < Y →
      Y < c * DensityCounts.count (CollatzDensity.Predecessor 1) (Y+1) := by
  exact PrefixSchedule.positive_iff_counts.mp hpos

/-- Full capture at one time is sufficient to pass, but is not tested. -/
theorem complete_prefix {c : ℕ}
    (h : ∀ Y : ℕ, 0 < Y → Y < c * DensityCounts.count hit (Y+1)) (X : ℕ) :
    ∃ T : ℕ, ∀ Y : ℕ, 0 < Y → Y ≤ X →
      witnessed Y T = Inverse.hits Y ∧ Y < c * (witnessed Y T).card := by
  obtain ⟨T, ht⟩ := witnessed_eq X
  refine ⟨T, ?_⟩
  intro Y hy hyx
  have he := PrefixSchedule.restrict_exact hyx ht
  refine ⟨he, ?_⟩
  rw [he, hits_count]
  exact h Y hy

theorem checks_iff_counts (c : ℕ) :
    (∀ X : ℕ, ∃ T : ℕ, check c X T = true) ↔
      ∀ Y : ℕ, 0 < Y → Y < c * DensityCounts.count hit (Y+1) := by
  exact (PrefixSchedule.counts_iff_check c).symm

/-- A fixed denominator gives a non-strict floor at the limit. -/
theorem floor_of_checks {c : ℕ} (hc : 0 < c)
    (h : ∀ X : ℕ, ∃ T : ℕ, check c X T = true)
    {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) : 1 / (c : ℝ) ≤ δ := by
  exact PrefixSchedule.lower_of_counts hc ((checks_iff_counts c).mp h) ht

theorem positive_iff_checks :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, ∃ T : ℕ, check c X T = true :=
  PrefixSchedule.positive_iff_checks

#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.positive_iff_checks

end CollatzDeltaOne.Positive.Trimmed.Prefix
