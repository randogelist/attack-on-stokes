import Frontdoor.EventualClippingEdge

/-! AX05.2: use the actual parent eventual clipping theorem.
Initial source candidate; native elaboration pending. -/

noncomputable section

open Filter

namespace NumberTheory.FrontdoorSpecialisation2

open NumberTheory.Frontdoor

/-- Interior weights eventually dominate the prescribed positive power
of the actual denominator, not an independently chosen weight. -/
theorem ax05_eventual_weight_lower
    (b : ℕ) (hb : 2 ≤ b) (σ : ℝ) (hs : 0 < σ) (ht : σ < 1) :
    ∀ᶠ n : ℕ in atTop,
      (denom b n : ℝ) ^ exponent σ ≤ (weight b σ n : ℝ) := by
  obtain ⟨J, hJ⟩ := eventual_weight_eq_ceil b hb σ hs ht
  refine eventually_atTop.2 ⟨J, ?_⟩
  intro n hn
  rw [hJ n hn]
  exact Nat.le_ceil _

end NumberTheory.FrontdoorSpecialisation2
