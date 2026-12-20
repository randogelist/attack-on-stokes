import Zeta7Spine.NormalizedCofinalBridge
import Zeta7Spine.PolynomialBridge
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
E02. Actual weight-seven determinant, canonical denominator and fixed
small/large prime partition. The exact product and log readouts must be
theorems, not unrelated provider fields. Source candidate only.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.L1RNG

structure MomentFamily where
  dimension : ℕ → ℕ
  numerator : ℕ → ℚ[X]
  poles : (k : ℕ) → Fin (dimension k) → ℕ

namespace MomentFamily

def raw (F : MomentFamily) (k : ℕ) : ℚ[X] :=
  AffineMomentDeterminant.momentDeterminant (F.numerator k) (F.poles k)

def normalized (F : MomentFamily) (k : ℕ) : ℚ[X] :=
  NormalizedCofinalBridge.normalizedMoment (F.numerator k) (F.poles k)

def cleared (F : MomentFamily) (k : ℕ) : ℤ[X] :=
  NormalizedCofinalBridge.clearedMoment (F.numerator k) (F.poles k)

def denominator (F : MomentFamily) (k : ℕ) : ℕ :=
  CanonicalNormalization.denominator (F.normalized k)

def cost (F : MomentFamily) (k p : ℕ) : ℕ :=
  (F.denominator k).factorization p

def smallPrimes (F : MomentFamily) (k : ℕ) : Finset ℕ :=
  (F.denominator k).primeFactors.filter (fun p => p ≤ k / 5)

def largePrimes (F : MomentFamily) (k : ℕ) : Finset ℕ :=
  (F.denominator k).primeFactors.filter (fun p => ¬ p ≤ k / 5)

def smallDenominator (F : MomentFamily) (k : ℕ) : ℕ :=
  ∏ p ∈ F.smallPrimes k, p ^ F.cost k p

def largeDenominator (F : MomentFamily) (k : ℕ) : ℕ :=
  ∏ p ∈ F.largePrimes k, p ^ F.cost k p

theorem denominator_pos (F : MomentFamily) (k : ℕ) :
    0 < F.denominator k :=
  CanonicalNormalization.denominator_pos (F.normalized k)

theorem denominator_split (F : MomentFamily) (k : ℕ) :
    F.denominator k = F.largeDenominator k * F.smallDenominator k := by
  calc
    F.denominator k =
        ∏ p ∈ (F.denominator k).primeFactors, p ^ F.cost k p :=
      Nat.prod_primeFactors_pow_factorization (F.denominator_pos k).ne'
    _ = F.largeDenominator k * F.smallDenominator k := by
      symm
      exact Finset.prod_filter_not_mul_prod_filter
        (F.denominator k).primeFactors (fun p => p ≤ k / 5)
        (fun p => p ^ F.cost k p)

theorem small_pos (F : MomentFamily) (k : ℕ) :
    0 < F.smallDenominator k := by
  have hp := F.denominator_pos k
  rw [F.denominator_split k] at hp
  apply Nat.pos_of_ne_zero
  intro hz
  simp [hz] at hp

theorem large_pos (F : MomentFamily) (k : ℕ) :
    0 < F.largeDenominator k := by
  have hp := F.denominator_pos k
  rw [F.denominator_split k] at hp
  apply Nat.pos_of_ne_zero
  intro hz
  simp [hz] at hp

theorem prime_of_mem_small (F : MomentFamily) (k p : ℕ)
    (hp : p ∈ F.smallPrimes k) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem log_prime_nonneg (F : MomentFamily) (k p : ℕ)
    (hp : p ∈ F.smallPrimes k) : 0 ≤ Real.log (p : ℝ) := by
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ (2 : ℕ))
    (F.prime_of_mem_small k p hp).two_le
  exact Real.log_nonneg (by exact_mod_cast hp1)

theorem log_smallDenominator (F : MomentFamily) (k : ℕ) :
    Real.log (F.smallDenominator k : ℝ) =
      ∑ p ∈ F.smallPrimes k, (F.cost k p : ℝ) * Real.log (p : ℝ) := by
  have hn : ∀ p ∈ F.smallPrimes k,
      ((p : ℝ) ^ F.cost k p) ≠ 0 := by
    intro p hp
    have hpos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (F.prime_of_mem_small k p hp).pos
    exact pow_ne_zero _ hpos.ne'
  simp only [smallDenominator, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod hn]
  simp only [Real.log_pow]

/-- Fixed actual standard zeta value, not a free real parameter. -/
def zetaValue : ℝ := (riemannZeta (7 : ℂ)).re

def analyticFactor (F : MomentFamily) (k : ℕ) : ℝ :=
  (F.normalized k).eval₂ (Rat.castHom ℝ) zetaValue *
    (F.largeDenominator k : ℝ)

def RawPositive (F : MomentFamily) (k : ℕ) : Prop :=
  0 < (F.raw k).eval₂ (Rat.castHom ℝ) zetaValue

def AdmissibleAt (F : MomentFamily) (k : ℕ) : Prop :=
  F.dimension k ≤ k ∧
    AffineMomentDeterminant.PoleHypotheses (F.poles k)

theorem cleared_degree (F : MomentFamily) (k : ℕ)
    (hk : F.dimension k ≤ k) : (F.cleared k).natDegree ≤ k :=
  (CanonicalNormalization.natDegree_integerPolynomial_le
    (F.normalized k)).trans
      ((CanonicalNormalization.natDegree_positiveNormalize_le
        (F.raw k)).trans
        ((AffineMomentDeterminant.momentDeterminant_natDegree_le
          (F.numerator k) (F.poles k)).trans hk))

theorem analyticFactor_pos (F : MomentFamily) (k : ℕ)
    (hraw : F.RawPositive k) : 0 < F.analyticFactor k := by
  have hnormal := CanonicalNormalization.eval₂_positiveNormalize_pos
    (F.raw k) zetaValue hraw
  have hlarge : (0 : ℝ) < (F.largeDenominator k : ℝ) :=
    Nat.cast_pos.mpr (F.large_pos k)
  exact mul_pos hnormal hlarge

theorem cleared_eval (F : MomentFamily) (k : ℕ) :
    PolynomialLattice.realEval (F.cleared k) zetaValue =
      F.analyticFactor k * (F.smallDenominator k : ℝ) := by
  change (CanonicalNormalization.integerPolynomial (F.normalized k)).eval₂
    (Int.castRingHom ℝ) zetaValue =
      ((F.normalized k).eval₂ (Rat.castHom ℝ) zetaValue *
        (F.largeDenominator k : ℝ)) * (F.smallDenominator k : ℝ)
  rw [CanonicalNormalization.eval₂_integerPolynomial, ← MomentFamily.denominator,
    F.denominator_split k, Nat.cast_mul]
  ring

end MomentFamily

/-- The finite integral-plus-rank accounting used by a local matrix sieve.
A separate checked proof must show the actual canonical cost is at most this
sum. Merely providing the pairs is not admission. -/
def rankBudget (terms : List (ℕ × ℕ)) : ℕ :=
  (terms.map (fun x => x.1 * x.2)).sum

end Zeta7Spine.L1RNG
