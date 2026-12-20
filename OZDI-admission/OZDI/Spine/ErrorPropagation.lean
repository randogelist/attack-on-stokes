import OZDI.Spine.Separation

namespace OZDI

/-- Composition of a polynomial Lipschitz bound and a jet error bound. -/
theorem propagated_error {ι : Type*} (P : (ι → ℝ) → ℝ)
    (x y : ι → ℝ) (C E : ℝ) (hC : 0 ≤ C)
    (hjet : ∀ i, |x i - y i| ≤ E)
    (hpoly : ∀ r : ℝ, (∀ i, |x i - y i| ≤ r) →
      |P x - P y| ≤ C * r) :
    |P x - P y| ≤ C * E := by
  exact hpoly E hjet

/-- Direct certification using a propagated polynomial error. -/
theorem propagated_certificate {ι : Type*} (P : (ι → ℝ) → ℝ)
    (x y : ι → ℝ) (C E : ℝ)
    (hpoly : |P x - P y| ≤ C * E)
    (hgap : C * E < |P x|) : P y ≠ 0 := by
  intro h
  rw [h, sub_zero] at hpoly
  exact (not_lt_of_ge hpoly) hgap

end OZDI
