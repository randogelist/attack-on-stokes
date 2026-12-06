import OddZetaConditional.Zeta7EulerEnclosure
import Mathlib.Data.Nat.Choose.Sum

/-!
# Positive harmonic evaluation of the Euler partial sums

The rational harmonic recurrence is proved equal to the alternating
inverse-power binomial differences. In weight seven this gives an exact
positive formula for the existing Euler partial sum, without replacing
the actual zeta value or assuming irrationality.

The recurrence is an exact rational specification. A separately memoized
implementation may reuse its two-dimensional table; no runtime bound for
the recursive definition is claimed here.

PREPARED_SOURCE. Native elaboration and the exact submitted target determine
the work-check evidence for this file. No new research assumption is used.
-/

set_option autoImplicit false

open scoped BigOperators

namespace AttackOnZeta.Zeta7PositiveEuler

open Zeta7EulerCertificate Zeta7EulerEnclosure

/-- Positive complete-harmonic recurrence, with degree first. -/
def harmonic : ℕ → ℕ → ℚ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | m + 1, n + 1 =>
      harmonic (m + 1) n + harmonic m (n + 1) / ((n + 1 : ℕ) : ℚ)
termination_by m n => m + n
decreasing_by all_goals omega

@[simp] theorem harmonic_zero_degree (n : ℕ) : harmonic 0 n = 1 := by
  rw [harmonic]

@[simp] theorem harmonic_zero_length (m : ℕ) : harmonic (m + 1) 0 = 0 := by
  rw [harmonic]

theorem harmonic_succ (m n : ℕ) :
    harmonic (m + 1) (n + 1) =
      harmonic (m + 1) n + harmonic m (n + 1) / ((n + 1 : ℕ) : ℚ) := by
  rw [harmonic]

@[simp] theorem harmonic_one (m : ℕ) : harmonic m 1 = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simpa [harmonic_succ] using ih

theorem harmonic_nonneg (m n : ℕ) : 0 ≤ harmonic m n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          rw [harmonic_succ]
          exact add_nonneg ihn (div_nonneg (ih (n + 1)) (by positivity))

theorem harmonic_le_succ (m n : ℕ) : harmonic m n ≤ harmonic m (n + 1) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [harmonic_succ]
      exact le_add_of_nonneg_right
        (div_nonneg (harmonic_nonneg m (n + 1)) (by positivity))

/-- Inverse-power binomial difference; the exponent may also be zero. -/
def inverseDifference (m j : ℕ) : ℚ :=
  (Finset.range (j + 1)).sum (fun r =>
    (-1 : ℚ) ^ r * (Nat.choose j r : ℚ) / (((r + 1 : ℕ) : ℚ) ^ m))

@[simp] theorem inverseDifference_at_zero (m : ℕ) : inverseDifference m 0 = 1 := by
  simp [inverseDifference]

private theorem inverseDifference_zero_succ (j : ℕ) :
    inverseDifference 0 (j + 1) = 0 := by
  have h := add_pow (-1 : ℚ) 1 (j + 1)
  simpa [inverseDifference] using h.symm

/-- The coefficient identity needed for the two-index recurrence. -/
private theorem choose_weight_relation (n r : ℕ) (hr : r ≤ n + 1) :
    (n + 2) * Nat.choose (n + 1) r =
      (n + 1) * Nat.choose n r + (r + 1) * Nat.choose (n + 1) r := by
  have hc := Nat.choose_mul_succ_eq n r
  have hs : (n + 1 - r) + (r + 1) = n + 2 := by omega
  calc
    _ = ((n + 1 - r) + (r + 1)) * Nat.choose (n + 1) r := by rw [hs]
    _ = (n + 1 - r) * Nat.choose (n + 1) r +
        (r + 1) * Nat.choose (n + 1) r := by ring
    _ = _ := by nlinarith only [hc]

private theorem inverseDifference_step_term (m n r : ℕ) (hr : r ≤ n + 1) :
    ((n + 2 : ℕ) : ℚ) *
        ((-1 : ℚ) ^ r * (Nat.choose (n + 1) r : ℚ) /
          (((r + 1 : ℕ) : ℚ) ^ (m + 1))) =
      ((n + 1 : ℕ) : ℚ) *
        ((-1 : ℚ) ^ r * (Nat.choose n r : ℚ) /
          (((r + 1 : ℕ) : ℚ) ^ (m + 1))) +
      (-1 : ℚ) ^ r * (Nat.choose (n + 1) r : ℚ) /
        (((r + 1 : ℕ) : ℚ) ^ m) := by
  have hcoef : ((n + 2 : ℕ) : ℚ) * (Nat.choose (n + 1) r : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.choose n r : ℚ) +
        ((r + 1 : ℕ) : ℚ) * (Nat.choose (n + 1) r : ℚ) := by
    exact_mod_cast choose_weight_relation n r hr
  have ha : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  calc
    _ = (-1 : ℚ) ^ r *
        (((n + 2 : ℕ) : ℚ) * (Nat.choose (n + 1) r : ℚ)) /
          (((r + 1 : ℕ) : ℚ) ^ (m + 1)) := by ring
    _ = (-1 : ℚ) ^ r *
        (((n + 1 : ℕ) : ℚ) * (Nat.choose n r : ℚ) +
          ((r + 1 : ℕ) : ℚ) * (Nat.choose (n + 1) r : ℚ)) /
            (((r + 1 : ℕ) : ℚ) ^ (m + 1)) := by rw [hcoef]
    _ = _ := by
      rw [pow_succ]
      field_simp [ha, pow_ne_zero m ha] <;> ring

/-- This finite identity supplies the harmonic recurrence after normalization. -/
theorem inverseDifference_step (m n : ℕ) :
    ((n + 2 : ℕ) : ℚ) * inverseDifference (m + 1) (n + 1) =
      ((n + 1 : ℕ) : ℚ) * inverseDifference (m + 1) n +
        inverseDifference m (n + 1) := by
  have hext :
      (Finset.range (n + 2)).sum (fun r =>
        (-1 : ℚ) ^ r * (Nat.choose n r : ℚ) /
          (((r + 1 : ℕ) : ℚ) ^ (m + 1))) = inverseDifference (m + 1) n := by
    rw [Finset.sum_range_succ]
    simp [inverseDifference]
  rw [← hext]
  unfold inverseDifference
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  exact inverseDifference_step_term m n r (by
    have := Finset.mem_range.mp hr
    omega)

private theorem inverseDifference_one_normalized (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * inverseDifference 1 n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := inverseDifference_step 0 n
      rw [inverseDifference_zero_succ, ih, add_zero] at h
      exact h

/-- Exact binomial-to-positive-harmonic identity, for every degree. -/
theorem harmonic_eq_normalized_difference (m n : ℕ) :
    harmonic m (n + 1) =
      ((n + 1 : ℕ) : ℚ) * inverseDifference (m + 1) n := by
  induction m generalizing n with
  | zero =>
      rw [harmonic_zero_degree, inverseDifference_one_normalized]
  | succ m ih =>
      induction n with
      | zero => simp
      | succ n ihn =>
          have hden : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hprev : harmonic m (n + 2) =
              ((n + 2 : ℕ) : ℚ) * inverseDifference (m + 1) (n + 1) :=
            ih (n + 1)
          have hcancel :
              (((n + 2 : ℕ) : ℚ) * inverseDifference (m + 1) (n + 1)) /
                ((n + 2 : ℕ) : ℚ) = inverseDifference (m + 1) (n + 1) := by
            field_simp [hden]
          rw [harmonic_succ, ihn, hprev, hcancel]
          exact (inverseDifference_step (m + 1) n).symm

theorem inverseDifference_eq_harmonic_div (m n : ℕ) :
    inverseDifference (m + 1) n =
      harmonic m (n + 1) / ((n + 1 : ℕ) : ℚ) := by
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  have h := harmonic_eq_normalized_difference m n
  nlinarith only [h]

/-- The seventh inverse-power difference is exactly the existing real d_j. -/
theorem inverseDifference_seven_cast (j : ℕ) :
    (inverseDifference 7 j : ℝ) = diff j := by
  unfold inverseDifference diff
  push_cast
  apply Finset.sum_congr rfl
  intro r _
  simp only [reciprocal, div_eq_mul_inv, one_mul, mul_one]

/-- Positive rational readout of the actual Euler coefficient. -/
theorem diff_eq_harmonic (j : ℕ) :
    diff j = ((harmonic 6 (j + 1) / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
  rw [← inverseDifference_seven_cast, inverseDifference_eq_harmonic_div 6 j]

/-- Exact rational evaluator, indexed from zero to match eulerPartial. -/
def positiveEulerPartial (J : ℕ) : ℚ :=
  (Finset.range J).sum (fun j =>
    harmonic 6 (j + 1) / (((j + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (j + 1)))

/-- The positive recurrence evaluates precisely the existing Euler partial sum. -/
theorem positiveEulerPartial_readout (J : ℕ) :
    (positiveEulerPartial J : ℝ) = eulerPartial J := by
  unfold positiveEulerPartial eulerPartial
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [diff_eq_harmonic]
  push_cast
  rw [div_div]

/-- The positive rational evaluator reads out the same exact lower endpoint. -/
theorem positiveEulerLower_readout (J : ℕ) :
    (64 / 63 : ℝ) * (positiveEulerPartial J : ℝ) =
      (eulerNum J : ℝ) / (eulerDen J : ℝ) := by
  rw [positiveEulerPartial_readout, eulerLower_readout]

theorem positiveEulerPartial_nonneg (J : ℕ) : 0 ≤ positiveEulerPartial J := by
  unfold positiveEulerPartial
  apply Finset.sum_nonneg
  intro j _
  exact div_nonneg (harmonic_nonneg 6 (j + 1)) (by positivity)

/-- The harmonic evaluator can be substituted in the passed enclosure. -/
theorem zeta7_positiveEuler_bounds (J : ℕ) :
    (64 / 63 : ℝ) * (positiveEulerPartial J : ℝ) ≤ oddZeta 3 ∧
      oddZeta 3 ≤ (64 / 63 : ℝ) * (positiveEulerPartial J : ℝ) +
        (64 / 63 : ℝ) / (2 : ℝ) ^ J := by
  have h := ZETA7_EULER_ENCLOSURE J
  rw [add_div, eulerLower_readout, eulerWidth_readout] at h
  simpa only [positiveEulerPartial_readout] using h

end AttackOnZeta.Zeta7PositiveEuler
