import OddZetaConditional.UniformAdjacentSaturation

/-!
# A necessary primitive-denominator condition for adjacent admission

An adjacent certificate cannot use a pair whose previous reduced
denominator divides the next reduced denominator. The proof uses the
literal integer cross-numerator of the same two rational roots.

This is a necessary condition, not a converse: nonnested denominators
alone do not establish an adjacent certificate. No research axiom is added.
PREPARED_SOURCE: static preparation only; native evidence is separate.
-/

set_option autoImplicit false

namespace AttackOnZeta.UniformAdjacentPrimitiveArithmetic

open UniformAdjacentAdmission UniformAdjacentSaturation

theorem crossNumerator_pos_of_cost_pos
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n) :
    0 < crossNumerator r J n := by
  have hden : (0 : ℚ) < ((r J n).den : ℚ) := by
    exact_mod_cast (r J n).den_pos
  have hcross : (0 : ℚ) < (crossNumerator r J n : ℚ) := by
    rw [crossNumerator_cast_identity]
    exact mul_pos hden hcost
  exact_mod_cast hcross

/-- Positive cost and nested reduced denominators force the cross-numerator
to be at least the previous denominator. -/
theorem previous_den_le_crossNumerator_of_dvd
    (r : ℕ → ℕ → ℚ) (J n : ℕ) (hcost : 0 < cost r J n)
    (hdiv : (r J n).den ∣ (r (J + 1) n).den) :
    ((r J n).den : ℤ) ≤ crossNumerator r J n := by
  obtain ⟨t, ht⟩ := hdiv
  let z : ℤ := (r (J + 1) n).num - (r J n).num * (t : ℤ)
  have heq : crossNumerator r J n = ((r J n).den : ℤ) * z := by
    dsimp only [crossNumerator, z]
    rw [ht]
    push_cast
    ring
  have hden : (0 : ℤ) < ((r J n).den : ℤ) := by
    exact_mod_cast (r J n).den_pos
  have hcross := crossNumerator_pos_of_cost_pos r J n hcost
  have hz : 0 < z := by
    by_contra hn
    have hprod : ((r J n).den : ℤ) * z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hden.le (le_of_not_gt hn)
    rw [← heq] at hprod
    omega
  have hz1 : (1 : ℤ) ≤ z := by omega
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hz1 hden.le

/-- Even the first positive budget requires the reduced denominator
to lose at least one previous denominator factor. -/
theorem adjacentCheck_forces_denominator_not_dvd
    (r : ℕ → ℕ → ℚ) (B J n : ℕ) (hB : 1 ≤ B)
    (hcost : 0 < cost r J n) (hcheck : AdjacentCheck r B J n) :
    ¬ (r J n).den ∣ (r (J + 1) n).den := by
  intro hdiv
  have hcross := crossNumerator_pos_of_cost_pos r J n hcost
  have hfloor := previous_den_le_crossNumerator_of_dvd r J n hcost hdiv
  have hBInt : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hscaled : crossNumerator r J n ≤ (B : ℤ) * crossNumerator r J n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hBInt hcross.le
  have hsmall : (B : ℤ) * crossNumerator r J n < ((r J n).den : ℤ) :=
    (adjacentCheck_iff_crossCheck r B J n).mp hcheck
  exact (not_lt_of_ge (hfloor.trans hscaled)) hsmall

/-- Positive families with nested reduced denominators cannot satisfy
adjacent admission, regardless of convergence of their real errors. -/
theorem not_adjacentAdmission_of_nested_reduced_denominators
    (r : ℕ → ℕ → ℚ) (hcost : ∀ J n : ℕ, 0 < cost r J n)
    (hnested : ∀ J n : ℕ, (r J n).den ∣ (r (J + 1) n).den) :
    ¬ AdjacentAdmission r := by
  intro h
  obtain ⟨J, n, hc⟩ := h 1 (by omega)
  exact adjacentCheck_forces_denominator_not_dvd r 1 J n (by omega)
    (hcost J n) hc (hnested J n)

end AttackOnZeta.UniformAdjacentPrimitiveArithmetic
