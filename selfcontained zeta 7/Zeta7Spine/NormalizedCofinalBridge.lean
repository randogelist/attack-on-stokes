import Zeta7Spine.CanonicalNormalization
import Zeta7Spine.AffineMomentDeterminant
import Zeta7Spine.ZetaSevenBridge

/-!
# B06: construct the integer moment family before applying the cofinal receiver

For each supplied finite numerator and pole list, this bridge constructs
the rational affine moment determinant, normalizes by its absolute leading
coefficient, and clears its canonical coefficient denominator. The integer
polynomial family and its evaluation factorization are consequences of
these constructions, rather than additional theorem inputs.

The raw positive evaluation at Mathlib's actual zeta-seven value, the exact
split of the canonical denominator, the eventual analytic estimate, and
the cofinal square budgets remain explicit hypotheses. Positivity of both
natural denominator factors follows from the canonical denominator's
positivity. No cofinal arithmetic supply is constructed here.

This module depends only on the already published E05, E06, and B03
endpoints. Prepared source and static inspection are distinct from a native
work pass or final certification.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.NormalizedCofinalBridge

/-- The finite moment determinant normalized by its absolute leading coefficient. -/
abbrev normalizedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℚ[X] :=
  CanonicalNormalization.positiveNormalize
    (AffineMomentDeterminant.momentDeterminant W poles)

/-- The integer polynomial obtained by clearing the exact canonical denominator. -/
abbrev clearedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℤ[X] :=
  CanonicalNormalization.integerPolynomial (normalizedMoment W poles)

/-- Construct the integer polynomial family from the finite moment formulas,
then apply the published actual-zeta cofinal square-budget receiver. -/
theorem zeta7_irrational_of_constructed_moment_budgets
    (h : ℕ → ℕ) (W : ℕ → ℚ[X])
    (poles : (k : ℕ) → Fin (h k) → ℕ)
    (Lsmall Llarge : ℕ → ℕ)
    (hh : ∀ k : ℕ, h k ≤ k)
    (hraw : ∀ k : ℕ,
      0 < (AffineMomentDeterminant.momentDeterminant (W k) (poles k)).eval₂
        (Rat.castHom ℝ) (riemannZeta (7 : ℂ)).re)
    (hsplit : ∀ k : ℕ,
      CanonicalNormalization.denominator (normalizedMoment (W k) (poles k)) =
        Llarge k * Lsmall k)
    (hanalytic : ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      Real.log
          ((normalizedMoment (W k) (poles k)).eval₂
            (Rat.castHom ℝ) (riemannZeta (7 : ℂ)).re * (Llarge k : ℝ)) ≤
        -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
          (k : ℝ) ^ (2 : ℕ))
    (hbudget : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      (Lsmall k) ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ))) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  have hproduct_ne_zero : ∀ k : ℕ, Llarge k * Lsmall k ≠ 0 := by
    intro k
    rw [← hsplit k]
    exact (CanonicalNormalization.denominator_pos
      (normalizedMoment (W k) (poles k))).ne'
  have hLlarge : ∀ k : ℕ, 0 < Llarge k := by
    intro k
    apply Nat.pos_of_ne_zero
    intro hz
    apply hproduct_ne_zero k
    rw [hz, zero_mul]
  have hLsmall : ∀ k : ℕ, 0 < Lsmall k := by
    intro k
    apply Nat.pos_of_ne_zero
    intro hz
    apply hproduct_ne_zero k
    rw [hz, mul_zero]
  refine ZetaSevenBridge.zeta7_irrational_of_cofinal_square_budgets
    (fun k : ℕ => clearedMoment (W k) (poles k))
    (fun k : ℕ =>
      (normalizedMoment (W k) (poles k)).eval₂
        (Rat.castHom ℝ) (riemannZeta (7 : ℂ)).re * (Llarge k : ℝ))
    Lsmall ?_ ?_ hLsmall ?_ hanalytic hbudget
  · intro k
    have hnormalized_degree :
        (normalizedMoment (W k) (poles k)).natDegree ≤ h k :=
      (CanonicalNormalization.natDegree_positiveNormalize_le
        (AffineMomentDeterminant.momentDeterminant (W k) (poles k))).trans
          (AffineMomentDeterminant.momentDeterminant_natDegree_le (W k) (poles k))
    exact (CanonicalNormalization.natDegree_integerPolynomial_le
      (normalizedMoment (W k) (poles k))).trans
        (hnormalized_degree.trans (hh k))
  · intro k
    have hnormal_pos := CanonicalNormalization.eval₂_positiveNormalize_pos
      (AffineMomentDeterminant.momentDeterminant (W k) (poles k))
      (riemannZeta (7 : ℂ)).re (hraw k)
    have hlarge_real : (0 : ℝ) < (Llarge k : ℝ) := by
      exact_mod_cast hLlarge k
    exact mul_pos hnormal_pos hlarge_real
  · intro k
    change (CanonicalNormalization.integerPolynomial
      (normalizedMoment (W k) (poles k))).eval₂ (Int.castRingHom ℝ)
        (riemannZeta (7 : ℂ)).re =
      ((normalizedMoment (W k) (poles k)).eval₂
        (Rat.castHom ℝ) (riemannZeta (7 : ℂ)).re * (Llarge k : ℝ)) *
          (Lsmall k : ℝ)
    rw [CanonicalNormalization.eval₂_integerPolynomial, hsplit k, Nat.cast_mul]
    ring

end Zeta7Spine.NormalizedCofinalBridge
