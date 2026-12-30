import CollatzUniformPrefixBound.main

/-! The same nonnegative constant controls the count, the harmonic
weight at any fixed threshold and the reciprocal tail at exponent 20. -/
namespace CollatzUniformPrefixBound

open ConditionalClosure ConditionalClosure.Reciprocal20
set_option autoImplicit false

/-- The order remains free until the count theorem specializes it. -/
theorem integer_mix_at (m : ℕ) : IntegerMix m :=
  Periods.integer_of_histogram (dyadic_histogram_at m)

theorem ternary_mix_at (m : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ TernaryMix m D :=
  integer_to_mix (integer_mix_at m)

theorem prefix_with_weights :
    ∃ C : ℝ, 0 ≤ C ∧ PrefixTailBound C (5001 / 100000) ∧
      (∀ Y X : ℕ, 1 ≤ Y →
        logWeight (OrbitTail Y) X ≤
          C * (Y : ℝ) ^ (-(5001 / 100000 : ℝ)) * ConditionalClosure.harmonic X) ∧
      (∀ X : ℕ, logWeight Exceptional20 X ≤
        2 + 3 * C / (1 - (2 : ℝ) ^ (1 - 20 * (5001 / 100000 : ℝ)))) ∧
      (∀ j X : ℕ, logWeight Exceptional20 X ≤
        logWeight Exceptional20 ⌊Real.exp ((2 : ℝ) ^ j)⌋₊ +
        (3 * C / (1 - (2 : ℝ) ^ (1 - 20 * (5001 / 100000 : ℝ)))) *
          ((2 : ℝ) ^ (1 - 20 * (5001 / 100000 : ℝ))) ^ j) := by
  obtain ⟨C,hC,h⟩ := main
  have hg := PrefixExponents.reciprocal_strict
  exact ⟨C,hC,h,fun _ X hY => fixed_weight h hY X,
    explicit_bound hC hg h, geometric_tail hC hg h⟩

/-- The reduced ratio is 2 raised to the power −1/5000. -/
theorem reduced_reciprocal_tail :
    ∃ C : ℝ, 0 ≤ C ∧ PrefixTailBound C (5001 / 100000) ∧
      ∀ j X : ℕ, logWeight Exceptional20 X ≤
        logWeight Exceptional20 ⌊Real.exp ((2 : ℝ) ^ j)⌋₊ +
        (3 * C / (1 - (2 : ℝ) ^ (-(1/5000 : ℝ)))) *
          ((2 : ℝ) ^ (-(1/5000 : ℝ))) ^ j := by
  obtain ⟨C,hC,h,_,_,ht⟩ := prefix_with_weights
  rw [PrefixExponents.reciprocal_gap] at ht
  exact ⟨C,hC,h,ht⟩

#print axioms CollatzUniformPrefixBound.prefix_with_weights

end CollatzUniformPrefixBound
