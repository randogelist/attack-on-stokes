import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Positive rational approximations: conditional irrationality receiver

All providers are ordinary theorem arguments. This module declares no
research axioms and does not assume the irrationality conclusion.
PREPARED_SOURCE: static review only; native work check not yet recorded.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.PositiveRationalApproximation

/-- Clearing both reduced denominators gives an explicit integer. -/
theorem rational_gap_integer_identity (q r : ℚ) :
    (((q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) : ℤ) : ℝ) =
      (q.den : ℝ) * (r.den : ℝ) * ((q : ℝ) - (r : ℝ)) := by
  have hqden : 0 < (q.den : ℝ) := by
    exact_mod_cast q.den_pos
  have hrden : 0 < (r.den : ℝ) := by
    exact_mod_cast r.den_pos
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  rw [Rat.cast_def, Rat.cast_def]
  field_simp [hqden.ne', hrden.ne'] <;> ring

/-- Strictly positive rational error has a positive integer numerator. -/
theorem rational_positive_gap_floor (q r : ℚ)
    (hgap : 0 < (q : ℝ) - (r : ℝ)) :
    1 ≤ (q.den : ℝ) * (r.den : ℝ) * ((q : ℝ) - (r : ℝ)) := by
  let z : ℤ := q.num * (r.den : ℤ) - r.num * (q.den : ℤ)
  have hz :
      (z : ℝ) =
        (q.den : ℝ) * (r.den : ℝ) * ((q : ℝ) - (r : ℝ)) :=
    rational_gap_integer_identity q r
  have hqden : 0 < (q.den : ℝ) := by
    exact_mod_cast q.den_pos
  have hrden : 0 < (r.den : ℝ) := by
    exact_mod_cast r.den_pos
  have hzposR : 0 < (z : ℝ) := by
    rw [hz]
    exact mul_pos (mul_pos hqden hrden) hgap
  have hzpos : (0 : ℤ) < z := by
    exact_mod_cast hzposR
  have hzOne : (1 : ℤ) ≤ z := by omega
  calc
    (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzOne
    _ = (q.den : ℝ) * (r.den : ℝ) *
        ((q : ℝ) - (r : ℝ)) := hz

/-- A positive approximation with a strict denominator budget excludes
one proposed rational value. -/
theorem ne_rational_of_positive_gap_budget
    (alpha : ℝ) (q r : ℚ) (u : ℝ)
    (hpos : 0 < alpha - (r : ℝ))
    (hupper : alpha - (r : ℝ) ≤ u)
    (hbudget : (q.den : ℝ) * (r.den : ℝ) * u < 1) :
    alpha ≠ (q : ℝ) := by
  intro hq
  have hgap : 0 < (q : ℝ) - (r : ℝ) := by
    simpa only [hq] using hpos
  have hupper' : (q : ℝ) - (r : ℝ) ≤ u := by
    simpa only [hq] using hupper
  have hfloor := rational_positive_gap_floor q r hgap
  have hfactor : 0 ≤ (q.den : ℝ) * (r.den : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hupper' hfactor
  exact (not_lt_of_ge (hfloor.trans hmul)) hbudget

/-- Arithmetic admission quantified over every possible denominator. -/
def ReducedDenominatorBudget
    (r : ℕ → ℕ → ℚ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∀ B : ℕ, 1 ≤ B →
    ∃ J m : ℕ,
      (B : ℝ) * ((r J m).den : ℝ) * u J m < 1

theorem irrational_of_positive_rational_approximations
    (alpha : ℝ)
    (r : ℕ → ℕ → ℚ)
    (u : ℕ → ℕ → ℝ)
    (hpos : ∀ J m : ℕ, 0 < alpha - (r J m : ℝ))
    (hupper : ∀ J m : ℕ, alpha - (r J m : ℝ) ≤ u J m)
    (hbudget : ReducedDenominatorBudget r u) :
    Irrational alpha := by
  classical
  by_contra hirr
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr
  obtain ⟨J, m, hsmall⟩ :=
    hbudget q.den (Nat.one_le_of_lt q.den_pos)
  exact
    (ne_rational_of_positive_gap_budget alpha q (r J m) (u J m)
      (hpos J m) (hupper J m) hsmall) hq

/-- Exact conversion of a real error budget into integer arithmetic. -/
theorem envelope_budget_iff_integer
    (B d J C : ℕ) (hC : 0 < C) :
    (B : ℝ) * (d : ℝ) *
        ((64 : ℝ) / (63 * (2 : ℝ) ^ J * (C : ℝ) ^ 2)) < 1 ↔
      64 * B * d < 63 * 2 ^ J * C ^ 2 := by
  have hCR : 0 < (C : ℝ) := by exact_mod_cast hC
  have hden : 0 < 63 * (2 : ℝ) ^ J * (C : ℝ) ^ 2 := by positivity
  have he :
      (B : ℝ) * (d : ℝ) *
          ((64 : ℝ) / (63 * (2 : ℝ) ^ J * (C : ℝ) ^ 2)) =
        (64 * (B : ℝ) * (d : ℝ)) /
          (63 * (2 : ℝ) ^ J * (C : ℝ) ^ 2) := by
    ring
  rw [he, div_lt_iff₀ hden, one_mul]
  constructor <;> intro h <;> exact_mod_cast h

/-- Generic receiver for the integer envelope used by Euler--Hankel. -/
theorem irrational_of_integer_envelope_budget
    (alpha : ℝ)
    (r : ℕ → ℕ → ℚ)
    (C : ℕ → ℕ)
    (hC : ∀ m : ℕ, 0 < C m)
    (hpos : ∀ J m : ℕ, 0 < alpha - (r J m : ℝ))
    (hupper : ∀ J m : ℕ,
      alpha - (r J m : ℝ) ≤
        (64 : ℝ) / (63 * (2 : ℝ) ^ J * (C m : ℝ) ^ 2))
    (hbudget : ∀ B : ℕ, 1 ≤ B →
      ∃ J m : ℕ,
        64 * B * (r J m).den < 63 * 2 ^ J * (C m) ^ 2) :
    Irrational alpha := by
  apply irrational_of_positive_rational_approximations
    alpha r
    (fun J m =>
      (64 : ℝ) / (63 * (2 : ℝ) ^ J * (C m : ℝ) ^ 2))
    hpos hupper
  intro B hB
  obtain ⟨J, m, hsmall⟩ := hbudget B hB
  exact
    ⟨J, m,
      (envelope_budget_iff_integer B (r J m).den J (C m) (hC m)).2
        hsmall⟩

end AttackOnZeta.PositiveRationalApproximation
