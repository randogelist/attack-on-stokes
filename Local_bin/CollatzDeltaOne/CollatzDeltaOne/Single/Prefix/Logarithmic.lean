import CollatzDeltaOne.Single.Prefix.Spine.ClockCriterion
import CollatzDeltaOne.Single.Prefix.Spine.Cell

/-! Consequences for ordinary orbits. The clock uses floor(log₂ X)
with the usual natural-number convention at X = 0. -/
namespace CollatzDeltaOne.Single.Prefix
open Filter Topology
set_option autoImplicit false

theorem positive_at_deadline :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
      ∀ᶠ X : ℕ in atTop, δ*(X:ℝ)/64 ≤ ((witnessed X (128 * Nat.log 2 X)).card : ℝ) := by
  obtain ⟨δ,hd,hu,ht⟩ := positive_prefix
  exact ⟨δ,hd,hu,ht,deadline_of_limit hd ht⟩

theorem clocked_tests : ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, test M X = true :=
  positive_iff_clocked.mp positive_prefix

theorem logarithmic_prefix :
    ∃ M : ℕ, 0 < M ∧ ∀ X Y : ℕ, Y ≤ X →
      Y ≤ M * (witnessed Y (128 * Nat.log 2 X)).card := by
  obtain ⟨M,hm,h⟩ := clocked_tests
  exact ⟨M,hm,common_time h⟩

end CollatzDeltaOne.Single.Prefix
