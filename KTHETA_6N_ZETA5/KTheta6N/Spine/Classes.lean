import KTheta6N.Spine.ClassProtected

open Filter KTheta
namespace KTheta6N
open HighGroups

/-- All four cardinality identities are independent of primality. -/
theorem classCounts {n p : ℕ} (h3 : 3 * n < p) (h8 : p ≤ 8 * n) :
    HighGroups.ClassCounts n p where
  protectedMax := k_le_three h3
  unprotectedMax := k_le_four h3
  protectedSum := protectedSum_eq h3 h8
  totalSum := totalSum_eq h3 h8

/-- Exact, still required, p-adic estimate for each sum indexed by its
set of selected labels. This concerns the full group including all row
assignments. The charge includes the two alternants and the row loss. -/
def GroupValuations : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3 * n < p → p ≤ 8 * n →
    ∀ T ∈ (exposed n p).powerset,
      Apery.GV p (groupTerm n p T) (groupDepth n p T : ℚ)

theorem high_of_valuations (h : GroupValuations) : CustomChain.HighCoefficients := by
  apply highCoefficients_of_groups
  unfold GroupValuations at h
  unfold GroupExpansion
  filter_upwards [h] with n hn
  intro p hp h3 h8
  exact ⟨classCounts h3 h8, hn p hp h3 h8⟩

end KTheta6N
