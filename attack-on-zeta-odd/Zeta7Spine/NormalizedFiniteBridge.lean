import Zeta7Spine.CanonicalNormalization
import Zeta7Spine.AffineMomentDeterminant
import Zeta7Spine.DenominatorBridge

/-!
# B05: a finite denominator bound from the constructed moment polynomial

This bridge constructs the rational moment determinant, normalizes by its
absolute leading coefficient, and clears its coefficients with the exact
canonical LCM. The degree and evaluation identities of the integer
polynomial are proved from these constructions.

The exact total denominator is split as `Llarge * Lsmall`. The analytic
factor includes `Llarge`; the integer square budget is imposed only on
`Lsmall`. Raw determinant positivity, the split, the analytic estimate,
and the square budget remain explicit finite inputs.

Prepared source and static inspection only. No assistant-local Lean, Lake,
kernel execution, or numerical evaluation has been performed. Intended
environment: Lean 4.33.0 and Mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace Zeta7Spine.NormalizedFiniteBridge

/-- The actual moment determinant divided by its absolute leading coefficient. -/
abbrev normalizedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℚ[X] :=
  CanonicalNormalization.positiveNormalize
    (AffineMomentDeterminant.momentDeterminant W poles)

/-- The integer polynomial obtained with the exact coefficient-denominator LCM. -/
abbrev clearedMoment {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ) : ℤ[X] :=
  CanonicalNormalization.integerPolynomial (normalizedMoment W poles)

/-- The normalized real determinant with the large denominator factor absorbed. -/
abbrev largeFactorValue {h : ℕ} (W : ℚ[X]) (poles : Fin h → ℕ)
    (x : ℝ) (Llarge : ℕ) : ℝ :=
  (normalizedMoment W poles).eval₂ (Rat.castHom ℝ) x * (Llarge : ℝ)

/-- Normalization and coefficient clearing do not increase the determinant degree. -/
theorem clearedMoment_natDegree_le {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) :
    (clearedMoment W poles).natDegree ≤ h :=
  (CanonicalNormalization.natDegree_integerPolynomial_le
    (normalizedMoment W poles)).trans
      ((CanonicalNormalization.natDegree_positiveNormalize_le
        (AffineMomentDeterminant.momentDeterminant W poles)).trans
          (AffineMomentDeterminant.momentDeterminant_natDegree_le W poles))

/-- The constructed integer polynomial evaluates to the normalized moment
value multiplied by its exact total denominator. -/
theorem clearedMoment_realEval {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (x : ℝ) :
    PolynomialLattice.realEval (clearedMoment W poles) x =
      (CanonicalNormalization.denominator (normalizedMoment W poles) : ℝ) *
        (normalizedMoment W poles).eval₂ (Rat.castHom ℝ) x :=
  CanonicalNormalization.eval₂_integerPolynomial (normalizedMoment W poles) x

/-- A supplied exact factorization of the total denominator gives the
factorization required by the finite square-budget receiver. -/
theorem clearedMoment_value_of_split {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (x : ℝ) (Lsmall Llarge : ℕ)
    (hsplit : CanonicalNormalization.denominator (normalizedMoment W poles) =
      Llarge * Lsmall) :
    PolynomialLattice.realEval (clearedMoment W poles) x =
      largeFactorValue W poles x Llarge * (Lsmall : ℝ) := by
  rw [clearedMoment_realEval, hsplit, Nat.cast_mul]
  simp only [largeFactorValue]
  ring

/-- Raw determinant positivity implies positivity of the normalized value. -/
theorem normalizedMoment_eval_pos {h : ℕ}
    (W : ℚ[X]) (poles : Fin h → ℕ) (x : ℝ)
    (hraw : 0 < (AffineMomentDeterminant.momentDeterminant W poles).eval₂
      (Rat.castHom ℝ) x) :
    0 < (normalizedMoment W poles).eval₂ (Rat.castHom ℝ) x :=
  CanonicalNormalization.eval₂_positiveNormalize_pos
    (AffineMomentDeterminant.momentDeterminant W poles) x hraw

/-- The constructed moment polynomial gives an exponential lower bound on
every positive denominator representing the target. The square budget is
on the small factor alone, not on the total canonical denominator. -/
theorem denominator_lower_bound_of_constructed_moment
    (h : ℕ) (W : ℚ[X]) (poles : Fin h → ℕ)
    (x : ℝ) (a b : ℤ) (k Lsmall Llarge : ℕ)
    (hb : 0 < b) (hk : 0 < k) (hh : h ≤ k)
    (hraw : 0 < (AffineMomentDeterminant.momentDeterminant W poles).eval₂
      (Rat.castHom ℝ) x)
    (hsplit : CanonicalNormalization.denominator (normalizedMoment W poles) =
      Llarge * Lsmall)
    (hanalytic : Real.log (largeFactorValue W poles x Llarge) ≤
      -((25493 : ℝ) / 72000 - (4837 : ℝ) / 1296000) *
        (k : ℝ) ^ (2 : ℕ))
    (hbudget : Lsmall ^ (2 : ℕ) ≤ 2 ^ (k ^ (2 : ℕ)))
    (hrep : x = (a : ℝ) / (b : ℝ)) :
    Real.exp (((4837 : ℝ) / 1296000) * (k : ℝ)) ≤ (b : ℝ) := by
  have hproduct : 0 < Llarge * Lsmall := by
    rw [← hsplit]
    exact CanonicalNormalization.denominator_pos (normalizedMoment W poles)
  have hfactors : 0 < Llarge ∧ 0 < Lsmall := ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hproduct),
    Nat.pos_of_ne_zero (fun h => by simp [h] at hproduct)⟩
  have hlargeR : (0 : ℝ) < (Llarge : ℝ) := by
    exact_mod_cast hfactors.1
  have hf : 0 < largeFactorValue W poles x Llarge :=
    mul_pos (normalizedMoment_eval_pos W poles x hraw) hlargeR
  exact DenominatorBridge.denominator_lower_bound_of_square_budget
    x (clearedMoment W poles) a b k Lsmall (largeFactorValue W poles x Llarge)
    hb hk ((clearedMoment_natDegree_le W poles).trans hh) hf hfactors.2
    (clearedMoment_value_of_split W poles x Lsmall Llarge hsplit)
    hanalytic hbudget hrep

end Zeta7Spine.NormalizedFiniteBridge
