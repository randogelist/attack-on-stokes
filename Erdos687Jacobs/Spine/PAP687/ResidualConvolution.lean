import Mathlib

/-!
PAP-687 downstream prelean: finite convolution/Fubini receiver.

This module formalizes the finite factor-pair rearrangement used
before the D202 Möbius-character estimate. The arithmetic
specialization and analytic Mertens input remain separate.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

/-- Finite factor-pair sum with the product cutoff. -/
def factorPairSum (f g : ℕ → ℂ) (X : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 X, ∑ b ∈ Finset.Icc 1 X,
    if a * b ≤ X then g a * f b else 0

/-- Exact interchange of the two finite factor variables. -/
theorem factorPairSum_swap (f g : ℕ → ℂ) (X : ℕ) :
    factorPairSum f g X =
      ∑ b ∈ Finset.Icc 1 X, ∑ a ∈ Finset.Icc 1 X,
        if a * b ≤ X then g a * f b else 0 := by
  classical
  unfold factorPairSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Nat.mul_comm a b]

/-- The factor-pair sum is a weighted sum of residual prefixes. -/
def residualPrefix (f : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ b ∈ Finset.Icc 1 Y, f b

/-- A fixed outer factor contributes precisely a truncated prefix
of the residual coefficient sequence. -/
theorem factorPairSum_eq_outerPrefixes
    (f g : ℕ → ℂ) (X : ℕ) :
    factorPairSum f g X =
      ∑ a ∈ Finset.Icc 1 X,
        g a * (∑ b ∈ Finset.Icc 1 X,
          if a * b ≤ X then f b else 0) := by
  classical
  unfold factorPairSum
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  by_cases h : a * b ≤ X
  · simp [h, mul_comm]
  · simp [h]

end Erdos687Jacobs.Spine.PAP687
