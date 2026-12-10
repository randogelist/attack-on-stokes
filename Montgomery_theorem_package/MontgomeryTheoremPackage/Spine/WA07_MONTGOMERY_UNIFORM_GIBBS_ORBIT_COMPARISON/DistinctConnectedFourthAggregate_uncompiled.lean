import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.PrimeConnectedAggregate_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

variable {β : Type*} [Fintype β]

/-- Pairwise distinctness of four shift coordinates. -/
def PairwiseDistinctFour (d₁ d₂ d₃ d₄ : β) : Prop :=
  d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₁ ≠ d₄ ∧
  d₂ ≠ d₃ ∧ d₂ ≠ d₄ ∧ d₃ ≠ d₄

/-- Distinct-shift part of a finite connected fourth aggregate. -/
def finiteDistinctConnectedFourAggregate
    {α : Type*} [Fintype α] (a : α → β → ℝ) : ℝ :=
  ∑ d₁ : β, ∑ d₂ : β, ∑ d₃ : β, ∑ d₄ : β,
    if PairwiseDistinctFour d₁ d₂ d₃ d₄ then
      finiteConnectedFourKernel a d₁ d₂ d₃ d₄
    else 0

/-- Repeated-shift complement of the connected fourth aggregate. -/
def finiteRepeatedConnectedFourAggregate
    {α : Type*} [Fintype α] (a : α → β → ℝ) : ℝ :=
  ∑ d₁ : β, ∑ d₂ : β, ∑ d₃ : β, ∑ d₄ : β,
    if PairwiseDistinctFour d₁ d₂ d₃ d₄ then 0
    else finiteConnectedFourKernel a d₁ d₂ d₃ d₄

/-- Exact distinct/repeated partition of the full connected aggregate. -/
theorem finiteConnectedFourAggregate_eq_distinct_add_repeated
    {α : Type*} [Fintype α] (a : α → β → ℝ) :
    finiteConnectedFourAggregate a =
      finiteDistinctConnectedFourAggregate a +
        finiteRepeatedConnectedFourAggregate a := by
  unfold finiteConnectedFourAggregate
    finiteDistinctConnectedFourAggregate
    finiteRepeatedConnectedFourAggregate
  simp_rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro d₁
  apply Fintype.sum_congr
  intro d₂
  apply Fintype.sum_congr
  intro d₃
  apply Fintype.sum_congr
  intro d₄
  by_cases h : PairwiseDistinctFour d₁ d₂ d₃ d₄ <;> simp [h]

/-- Literal pairwise-distinct connected coordinate for the actual prime window. -/
def discretePrimeDistinctConnectedFourthAggregate (X ℓ : ℕ) : ℝ :=
  finiteDistinctConnectedFourAggregate (discretePrimeCenteredAtom X ℓ)

/-- Literal repeated-shift complement for the actual prime window. -/
def discretePrimeRepeatedConnectedFourthAggregate (X ℓ : ℕ) : ℝ :=
  finiteRepeatedConnectedFourAggregate (discretePrimeCenteredAtom X ℓ)

/-- Exact prime aggregate decomposition. -/
theorem discretePrimeConnectedFourthAggregate_eq_distinct_add_repeated
    (X ℓ : ℕ) :
    discretePrimeConnectedFourthAggregate X ℓ =
      discretePrimeDistinctConnectedFourthAggregate X ℓ +
        discretePrimeRepeatedConnectedFourthAggregate X ℓ := by
  exact finiteConnectedFourAggregate_eq_distinct_add_repeated
    (discretePrimeCenteredAtom X ℓ)

/--
Research normal form on the genuinely four-distinct arithmetic coordinate.

The X^3 factor is the denominator-cleared form of the normalized cumulant
target X*ell/log^(4+delta).
-/
def DiscretePrimeDistinctConnectedFourthFlexibleLogSaving : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∀ ℓ : ℕ, 1 ≤ ℓ →
            (X : ℝ) ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
            (ℓ : ℝ) ≤ C₀ * (X : ℝ) /
              Real.log (Real.log (X : ℝ)) →
            max 0 (discretePrimeDistinctConnectedFourthAggregate X ℓ) ≤
              C * (X : ℝ) ^ 3 * (ℓ : ℝ) /
                (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ)

/--
The repeated-shift layer is intended to be theoremically negligible under the
existing RH second-moment and pointwise von-Mangoldt bounds.

This is deliberately exposed as a separate bridge target, not folded into the
research law.
-/
def RepeatedConnectedFourthNegligible : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          ∀ ℓ : ℕ, 1 ≤ ℓ →
            (X : ℝ) ^ (1 / 10 : ℝ) ≤ (ℓ : ℝ) →
            (ℓ : ℝ) ≤ C₀ * (X : ℝ) /
              Real.log (Real.log (X : ℝ)) →
            |discretePrimeRepeatedConnectedFourthAggregate X ℓ| ≤
              C * (X : ℝ) ^ 3 * (ℓ : ℝ) /
                (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ)

/--
Distinct research law plus repeated-pattern negligibility gives the full
discrete connected aggregate law, after spending no logarithmic reserve.
-/
theorem distinct_and_repeated_to_full
    (hDistinct : DiscretePrimeDistinctConnectedFourthFlexibleLogSaving)
    (hRepeated : RepeatedConnectedFourthNegligible) :
    DiscretePrimeConnectedFourthFlexibleLogSaving := by
  rcases hDistinct with ⟨δ, hδ, hD⟩
  refine ⟨δ, hδ, ?_⟩
  intro C₀ hC₀
  obtain ⟨C₁, hC₁, X₁, hX₁⟩ := hD C₀ hC₀
  obtain ⟨C₂, hC₂, X₂, hX₂⟩ := hRepeated δ hδ C₀ hC₀
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, max X₁ X₂, ?_⟩
  intro X hX ℓ hℓ hlow hupp
  have hd := hX₁ X ((le_max_left X₁ X₂).trans hX) ℓ hℓ hlow hupp
  have hr := hX₂ X ((le_max_right X₁ X₂).trans hX) ℓ hℓ hlow hupp
  rw [discretePrimeConnectedFourthAggregate_eq_distinct_add_repeated]
  have hrep :
      discretePrimeRepeatedConnectedFourthAggregate X ℓ ≤
        C₂ * (X : ℝ) ^ 3 * (ℓ : ℝ) /
          (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ) :=
    (le_abs_self _).trans hr
  have hmax :
      max 0
          (discretePrimeDistinctConnectedFourthAggregate X ℓ +
            discretePrimeRepeatedConnectedFourthAggregate X ℓ)
        ≤
      max 0 (discretePrimeDistinctConnectedFourthAggregate X ℓ) +
        max 0 (discretePrimeRepeatedConnectedFourthAggregate X ℓ) := by
    exact max_zero_add_le _ _
  have hrepmax :
      max 0 (discretePrimeRepeatedConnectedFourthAggregate X ℓ) ≤
        C₂ * (X : ℝ) ^ 3 * (ℓ : ℝ) /
          (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ) := by
    exact max_le (by positivity) hrep
  exact hmax.trans (by
    calc
      _ ≤
        C₁ * (X : ℝ) ^ 3 * (ℓ : ℝ) /
            (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ) +
        C₂ * (X : ℝ) ^ 3 * (ℓ : ℝ) /
            (primeFourthLogWeight (X : ℝ) ℓ) ^ (4 + δ) :=
          add_le_add hd hrepmax
      _ = _ := by ring)

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
