import CollatzDeltaOne.Positive.Trimmed.main
import CollatzDeltaOne.Positive.Trimmed.PrefixCriterion

/-!
These results specialize the independent finite prefix criterion using
the strict positivity declaration in Trimmed.main. The denominator is
uniform over all cutoffs. The time bound may grow with the cutoff.
-/

namespace CollatzDeltaOne.Positive.Trimmed.Prefix
open Filter Topology
set_option autoImplicit false

theorem limit :
    ∃! δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ, hp, hu, ht⟩ := CollatzDeltaOne.Positive.Trimmed.main
  refine ⟨δ, ⟨hp, hu, ht⟩, ?_⟩
  intro z hz
  exact tendsto_nhds_unique hz.2.2 (show Tendsto share atTop (𝓝 δ) from ht)

theorem all_counts :
    ∃ c : ℕ, 0 < c ∧ ∀ Y : ℕ, 0 < Y →
      Y < c * DensityCounts.count (CollatzDensity.Predecessor 1) (Y+1) :=
  all_counts_of_positive CollatzDeltaOne.Positive.Trimmed.main

theorem positive_lower : DensityCounts.PositiveLower (CollatzDensity.Predecessor 1) := by
  obtain ⟨c, hc, h⟩ := all_counts
  refine ⟨c, hc, 2, ?_⟩
  intro X hx
  cases X with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 hx)
  | succ Y => exact Nat.succ_le_of_lt (h Y (Nat.le_of_succ_le_succ hx))

/-- Uniform in the prefix length. T may depend on the outer cutoff X. -/
theorem main :
    ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, ∃ T : ℕ, ∀ Y : ℕ, 0 < Y → Y ≤ X →
      witnessed Y T = Inverse.hits Y ∧ Y < c * (witnessed Y T).card := by
  obtain ⟨c, hc, h⟩ := all_counts
  exact ⟨c, hc, complete_prefix h⟩

/-- The same denominator controls the limit and the least times at which
the bounded checks pass. No value for this denominator is specified. -/
theorem certificate :
    ∃ c : ℕ, 0 < c ∧ ∃ δ : ℝ, 1 / (c : ℝ) ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) ∧ ∃ τ : ℕ → ℕ, Monotone τ ∧
        Tendsto τ atTop atTop ∧ (∀ X : ℕ, 0 < X → X < c * 2^(τ X)) ∧
        ∀ X T : ℕ, check c X T = true ↔ τ X ≤ T := by
  obtain ⟨c, hc, h⟩ := positive_iff_checks.mp CollatzDeltaOne.Positive.Trimmed.main
  obtain ⟨δ, ⟨_, hu, ht⟩, _⟩ := limit
  obtain ⟨τ, hmono, hτ⟩ := first_times h
  have hpass (X : ℕ) : check c X (τ X) = true := (hτ X (τ X)).mpr le_rfl
  exact ⟨c, hc, δ, floor_of_checks hc h ht, hu, ht, τ, hmono, times_grow hpass,
    fun X hx => time_bound hx (hpass X), hτ⟩

#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.certificate
#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.limit
#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.all_counts
#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.positive_lower
#print axioms CollatzDeltaOne.Positive.Trimmed.Prefix.main

end CollatzDeltaOne.Positive.Trimmed.Prefix
