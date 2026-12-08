import DivisorComplement
import FactorExtremaMellin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Divisor Gibbs reflection

The divisor-complement involution transports the normalized Mellin weight at
parameter `s` to the normalized Mellin weight at parameter `-s`.  This is the
measure-level form of the divisor Mellin functional equation.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace FactorExtrema
namespace Mellin

/-- Normalized divisor Gibbs mass. -/
def gibbsMass (n : ℕ) (s : ℝ) (d : ℕ) : ℝ :=
  divisorWeight s d / divisorMellin n s

/-- Gibbs expectation of the logarithmic divisor coordinate. -/
def logDivisorExpectation (n : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, gibbsMass n s d * Real.log (d : ℝ)

/-- The divisor Mellin partition function is positive for positive `n`. -/
theorem divisorMellin_pos {n : ℕ} (hn : 0 < n) (s : ℝ) :
    0 < divisorMellin n s := by
  unfold divisorMellin
  apply Finset.sum_pos'
  · intro d hd
    exact (Real.exp_pos _).le
  · exact ⟨1, Nat.one_mem_divisors.mpr hn.ne', Real.exp_pos _⟩

/-- Every Gibbs mass is nonnegative. -/
theorem gibbsMass_nonneg {n d : ℕ} (hn : 0 < n) (s : ℝ) :
    0 ≤ gibbsMass n s d := by
  exact div_nonneg (Real.exp_pos _).le (divisorMellin_pos hn s).le

/-- Gibbs masses sum to one on the divisor spectrum. -/
theorem gibbsMass_sum_one {n : ℕ} (hn : 0 < n) (s : ℝ) :
    (∑ d ∈ n.divisors, gibbsMass n s d) = 1 := by
  unfold gibbsMass
  rw [← Finset.sum_div]
  change divisorMellin n s / divisorMellin n s = 1
  exact div_self (divisorMellin_pos hn s).ne'

/-- Divisor complementation transports `s`-Gibbs mass to `(-s)`-Gibbs mass. -/
theorem GIBBS_MASS_COMPLEMENT {n : ℕ} (hn : 0 < n)
    (d : DivisorComplement.Divisor n) (s : ℝ) :
    gibbsMass n s (n / d.1) = gibbsMass n (-s) d.1 := by
  have hnum :
      divisorWeight s (n / d.1) =
        Real.exp ((-s) * Real.log (n : ℝ)) * divisorWeight (-s) d.1 := by
    simpa only [neg_neg] using divisorWeight_complement hn d.2 (-s)
  have hden := DIVISOR_MELLIN_REFLECTION hn s
  have hZ : divisorMellin n s ≠ 0 := (divisorMellin_pos hn s).ne'
  unfold gibbsMass
  rw [hnum, hden]
  rw [show (-s) * Real.log (n : ℝ) =
      -(s * Real.log (n : ℝ)) by ring,
    Real.exp_neg]
  field_simp [Real.exp_ne_zero _, hZ]

/-- The logarithmic Gibbs expectation is reflected around `(log n)/2`. -/
theorem LOG_DIVISOR_EXPECTATION_REFLECTION {n : ℕ} (hn : 0 < n) (s : ℝ) :
    logDivisorExpectation n s + logDivisorExpectation n (-s) =
      Real.log (n : ℝ) := by
  have hreflect :
      logDivisorExpectation n (-s) =
        ∑ d ∈ n.divisors,
          gibbsMass n s d *
            (Real.log (n : ℝ) - Real.log (d : ℝ)) := by
    calc
      logDivisorExpectation n (-s) =
          ∑ d ∈ n.divisors,
            gibbsMass n (-s) (n / d) *
              Real.log (((n / d : ℕ) : ℝ)) := by
        symm
        simpa [logDivisorExpectation] using
          (Nat.sum_div_divisors n
            (fun d => gibbsMass n (-s) d * Real.log (d : ℝ)))
      _ = ∑ d ∈ n.divisors,
          gibbsMass n s d *
            (Real.log (n : ℝ) - Real.log (d : ℝ)) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [GIBBS_MASS_COMPLEMENT hn ⟨d, hd⟩ (-s), neg_neg,
          log_divisor_complement hn hd]
  rw [hreflect]
  unfold logDivisorExpectation
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, gibbsMass_sum_one hn s]
  ring

/-- The unbiased divisor law has mean logarithm `(log n)/2`. -/
theorem LOG_DIVISOR_EXPECTATION_ZERO {n : ℕ} (hn : 0 < n) :
    logDivisorExpectation n 0 = Real.log (n : ℝ) / 2 := by
  have h := LOG_DIVISOR_EXPECTATION_REFLECTION hn 0
  norm_num at h ⊢
  linarith

/-- Bundled measure-level reflection statement. -/
def GibbsComplementDuality (n : ℕ) : Prop :=
  (∀ s d, d ∈ n.divisors →
    gibbsMass n s (n / d) = gibbsMass n (-s) d) ∧
  (∀ s, logDivisorExpectation n s + logDivisorExpectation n (-s) =
    Real.log (n : ℝ))

/-- Every positive integer has the exact Gibbs complement duality. -/
theorem GIBBS_COMPLEMENT_DUALITY {n : ℕ} (hn : 0 < n) :
    GibbsComplementDuality n := by
  constructor
  · intro s d hd
    exact GIBBS_MASS_COMPLEMENT hn ⟨d, hd⟩ s
  · intro s
    exact LOG_DIVISOR_EXPECTATION_REFLECTION hn s

end Mellin
end FactorExtrema
