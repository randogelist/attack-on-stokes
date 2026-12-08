import FactorExtremaGibbs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# Centered moments, variance, and entropy reflection

Divisor complementation reflects the logarithmic coordinate about
`log(n) / 2` and transports the Gibbs law at `s` to the law at `-s`.
Consequently centered moments have exact parity, the true Gibbs variance is
even in `s`, and the canonical entropy is even in `s`.

At `s = 0`, every odd centered moment vanishes and the variance is the uniform
finite average of the squared centered logarithms.

Prepared source is universal and example-free. It is not a native work pass or
final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace FactorExtrema
namespace Mellin

/-- Logarithmic divisor coordinate centered at the complement fixed center. -/
def centeredLog (n d : ℕ) : ℝ :=
  Real.log (d : ℝ) - Real.log (n : ℝ) / 2

/-- Centered moment of the divisor Gibbs law. -/
def centeredMoment (n : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, gibbsMass n s d * centeredLog n d ^ k

/-- True variance of the logarithmic divisor coordinate about its Gibbs mean. -/
def logDivisorVariance (n : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ n.divisors,
    gibbsMass n s d *
      (Real.log (d : ℝ) - logDivisorExpectation n s) ^ 2

/-- Canonical finite Gibbs entropy in partition-function coordinates. -/
def gibbsEntropy (n : ℕ) (s : ℝ) : ℝ :=
  Real.log (divisorMellin n s) +
    s * logDivisorExpectation n s

/-- Divisor complementation negates the centered logarithmic coordinate. -/
theorem centeredLog_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) :
    centeredLog n (n / d) = -centeredLog n d := by
  unfold centeredLog
  rw [log_divisor_complement hn hd]
  ring

/-- Exact parity law for all centered Gibbs moments. -/
theorem CENTERED_MOMENT_REFLECTION {n : ℕ} (hn : 0 < n)
    (s : ℝ) (k : ℕ) :
    centeredMoment n (-s) k =
      (-1 : ℝ) ^ k * centeredMoment n s k := by
  calc
    centeredMoment n (-s) k =
        ∑ d ∈ n.divisors,
          gibbsMass n (-s) (n / d) *
            centeredLog n (n / d) ^ k := by
      symm
      simpa [centeredMoment] using
        (Nat.sum_div_divisors n
          (fun d => gibbsMass n (-s) d * centeredLog n d ^ k))
    _ = ∑ d ∈ n.divisors,
        gibbsMass n s d * (-centeredLog n d) ^ k := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [GIBBS_MASS_COMPLEMENT hn ⟨d, hd⟩ (-s), neg_neg,
        centeredLog_complement hn hd]
    _ = ∑ d ∈ n.divisors,
        (-1 : ℝ) ^ k *
          (gibbsMass n s d * centeredLog n d ^ k) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [show -centeredLog n d =
          (-1 : ℝ) * centeredLog n d by ring,
        mul_pow]
      ring
    _ = (-1 : ℝ) ^ k * centeredMoment n s k := by
      rw [centeredMoment, Finset.mul_sum]

/-- Even centered moments are invariant under `s ↦ -s`. -/
theorem centeredMoment_even_reflection {n k : ℕ} (hn : 0 < n)
    (s : ℝ) (hk : Even k) :
    centeredMoment n (-s) k = centeredMoment n s k := by
  rw [CENTERED_MOMENT_REFLECTION hn s k,
    hk.neg_one_pow, one_mul]

/-- Odd centered moments change sign under `s ↦ -s`. -/
theorem centeredMoment_odd_reflection {n k : ℕ} (hn : 0 < n)
    (s : ℝ) (hk : Odd k) :
    centeredMoment n (-s) k = -centeredMoment n s k := by
  rw [CENTERED_MOMENT_REFLECTION hn s k,
    hk.neg_one_pow, neg_one_mul]

/-- Every odd centered moment of the uniform divisor law vanishes. -/
theorem CENTERED_MOMENT_ZERO_ODD {n k : ℕ} (hn : 0 < n)
    (hk : Odd k) :
    centeredMoment n 0 k = 0 := by
  have h : centeredMoment n 0 k = -centeredMoment n 0 k := by
    simpa using centeredMoment_odd_reflection hn (0 : ℝ) hk
  linarith

/-- At zero parameter, the divisor Mellin function is the divisor count. -/
theorem divisorMellin_zero (n : ℕ) :
    divisorMellin n 0 = (n.divisors.card : ℝ) := by
  unfold divisorMellin divisorWeight
  simp

/-- At zero parameter, every divisor has equal Gibbs mass. -/
theorem gibbsMass_zero (n d : ℕ) :
    gibbsMass n 0 d = 1 / (n.divisors.card : ℝ) := by
  unfold gibbsMass divisorWeight
  rw [divisorMellin_zero]
  simp

/-- Uniform centered moments are literal finite averages. -/
theorem CENTERED_MOMENT_ZERO_EQ_AVERAGE (n k : ℕ) :
    centeredMoment n 0 k =
      (∑ d ∈ n.divisors, centeredLog n d ^ k) /
        (n.divisors.card : ℝ) := by
  calc
    centeredMoment n 0 k =
        ∑ d ∈ n.divisors,
          centeredLog n d ^ k / (n.divisors.card : ℝ) := by
      unfold centeredMoment
      apply Finset.sum_congr rfl
      intro d hd
      rw [gibbsMass_zero]
      ring
    _ = (∑ d ∈ n.divisors, centeredLog n d ^ k) /
        (n.divisors.card : ℝ) := by
      rw [Finset.sum_div]

/-- Complementation also negates displacement from the reflected Gibbs mean. -/
theorem expectationCentered_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) (s : ℝ) :
    Real.log (((n / d : ℕ) : ℝ)) -
        logDivisorExpectation n (-s) =
      -(Real.log (d : ℝ) - logDivisorExpectation n s) := by
  rw [log_divisor_complement hn hd]
  have h := LOG_DIVISOR_EXPECTATION_REFLECTION hn s
  linarith

/-- The true Gibbs variance is invariant under reflection of the parameter. -/
theorem LOG_DIVISOR_VARIANCE_REFLECTION {n : ℕ} (hn : 0 < n)
    (s : ℝ) :
    logDivisorVariance n (-s) = logDivisorVariance n s := by
  calc
    logDivisorVariance n (-s) =
        ∑ d ∈ n.divisors,
          gibbsMass n (-s) (n / d) *
            (Real.log (((n / d : ℕ) : ℝ)) -
              logDivisorExpectation n (-s)) ^ 2 := by
      symm
      simpa [logDivisorVariance] using
        (Nat.sum_div_divisors n
          (fun d => gibbsMass n (-s) d *
            (Real.log (d : ℝ) -
              logDivisorExpectation n (-s)) ^ 2))
    _ = ∑ d ∈ n.divisors,
        gibbsMass n s d *
          (-(Real.log (d : ℝ) -
            logDivisorExpectation n s)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [GIBBS_MASS_COMPLEMENT hn ⟨d, hd⟩ (-s), neg_neg,
        expectationCentered_complement hn hd s]
    _ = logDivisorVariance n s := by
      unfold logDivisorVariance
      apply Finset.sum_congr rfl
      intro d hd
      ring

/-- At zero parameter, the true variance is the second centered moment around
`log(n)/2`. -/
theorem LOG_DIVISOR_VARIANCE_ZERO_EQ_CENTERED_MOMENT {n : ℕ}
    (hn : 0 < n) :
    logDivisorVariance n 0 = centeredMoment n 0 2 := by
  unfold logDivisorVariance centeredMoment centeredLog
  rw [LOG_DIVISOR_EXPECTATION_ZERO hn]

/-- Exact uniform finite-average formula for logarithmic divisor variance. -/
theorem UNIFORM_LOG_DIVISOR_VARIANCE_FORMULA {n : ℕ} (hn : 0 < n) :
    logDivisorVariance n 0 =
      (∑ d ∈ n.divisors,
        (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) ^ 2) /
          (n.divisors.card : ℝ) := by
  rw [LOG_DIVISOR_VARIANCE_ZERO_EQ_CENTERED_MOMENT hn,
    CENTERED_MOMENT_ZERO_EQ_AVERAGE]
  rfl

/-- Logarithmic form of the divisor Mellin reflection equation. -/
theorem LOG_DIVISOR_MELLIN_REFLECTION {n : ℕ} (hn : 0 < n)
    (s : ℝ) :
    Real.log (divisorMellin n (-s)) =
      s * Real.log (n : ℝ) + Real.log (divisorMellin n s) := by
  rw [DIVISOR_MELLIN_REFLECTION hn s,
    Real.log_mul (Real.exp_ne_zero _)
      (divisorMellin_pos hn s).ne',
    Real.log_exp]

/-- Canonical Gibbs entropy is an even function of the Mellin parameter. -/
theorem GIBBS_ENTROPY_REFLECTION {n : ℕ} (hn : 0 < n)
    (s : ℝ) :
    gibbsEntropy n (-s) = gibbsEntropy n s := by
  unfold gibbsEntropy
  rw [LOG_DIVISOR_MELLIN_REFLECTION hn s]
  have hE :
      Real.log (n : ℝ) - logDivisorExpectation n (-s) =
        logDivisorExpectation n s := by
    have h := LOG_DIVISOR_EXPECTATION_REFLECTION hn s
    linarith
  calc
    s * Real.log (n : ℝ) + Real.log (divisorMellin n s) +
        (-s) * logDivisorExpectation n (-s) =
      Real.log (divisorMellin n s) +
        s * (Real.log (n : ℝ) - logDivisorExpectation n (-s)) := by
      ring
    _ = Real.log (divisorMellin n s) +
        s * logDivisorExpectation n s := by
      rw [hE]

/-- At zero parameter, entropy is the logarithm of the divisor count. -/
theorem GIBBS_ENTROPY_ZERO (n : ℕ) :
    gibbsEntropy n 0 = Real.log (n.divisors.card : ℝ) := by
  unfold gibbsEntropy
  rw [divisorMellin_zero]
  ring

/-- Bundled higher reflection structure. -/
def MomentEntropyDuality (n : ℕ) : Prop :=
  (∀ s k, centeredMoment n (-s) k =
    (-1 : ℝ) ^ k * centeredMoment n s k) ∧
  (∀ s, logDivisorVariance n (-s) = logDivisorVariance n s) ∧
  (∀ s, gibbsEntropy n (-s) = gibbsEntropy n s)

/-- Every positive integer has exact moment, variance, and entropy reflection. -/
theorem MOMENT_ENTROPY_DUALITY {n : ℕ} (hn : 0 < n) :
    MomentEntropyDuality n := by
  refine ⟨?_, ?_, ?_⟩
  · intro s k
    exact CENTERED_MOMENT_REFLECTION hn s k
  · intro s
    exact LOG_DIVISOR_VARIANCE_REFLECTION hn s
  · intro s
    exact GIBBS_ENTROPY_REFLECTION hn s

end Mellin
end FactorExtrema
