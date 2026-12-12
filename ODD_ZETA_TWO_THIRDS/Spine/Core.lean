import Spine.Count
import Spine.Scale
import Spine.Pigeonhole

namespace OddZetaTwoThirds

/-- BX09–10. Any sequence with the indicated small forms satisfies the
explicit cubic counting inequality. Specialization to odd zeta still
requires construction of those forms. -/
theorem count_bound_of_forms (x : ℕ → ℝ) (N : ℕ) (hN : 10^22 ≤ N)
    (forms : ∀ r : ℕ, 16 ≤ r →
      (10 : ℝ)^26 * (r : ℝ)^3 * Real.log (r : ℝ) ≤ (2 * (N : ℝ) + 1)^2 →
      ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
      ∀ Q : ℕ, 0 < Q → SmallForm x (Finset.Icc 1 N \ I) Q) :
    ((8 * (10 : ℝ)^9) * (count x N : ℝ))^3 * Real.log (N : ℝ) ≥ (N : ℝ)^2 := by
  apply scale_to_count N _ hN
  intro r hr hrN
  exact count_of_smallForm (forms r hr hrN)

end OddZetaTwoThirds
