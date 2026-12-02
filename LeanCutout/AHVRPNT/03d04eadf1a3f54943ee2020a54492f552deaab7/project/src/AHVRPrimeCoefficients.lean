import AHVRPrimeSupport
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Prime-power coefficients and finite Abel summation. -/

noncomputable section

namespace AHVR.PrimeReconstruction

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), (if n = 0 then 0 else twistCoeff χ n / (n : ℂ) ^ s)

def psiSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, twistCoeff χ n

/-- Exact finite Abel summation for the prime-power approximant. -/
theorem primeSum_by_parts {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) :
    primeSum χ X s =
      (X : ℂ) ^ (-s) * (∑ n ∈ Finset.range (X + 1), twistCoeff χ n) -
      ∑ k ∈ Finset.range X,
        (((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) *
          (∑ n ∈ Finset.range (k + 1), twistCoeff χ n) := by
  have hterm (n : ℕ) :
      (if n = 0 then 0 else twistCoeff χ n / (n : ℂ) ^ s) = (n : ℂ) ^ (-s) * twistCoeff χ n := by
    by_cases hn : n = 0
    · simp [hn, twistCoeff_zero]
    · simp [hn, Complex.cpow_neg, div_eq_mul_inv, mul_comm]
  have hsub : X + 1 - 1 = X := by omega
  simp only [primeSum, hterm]
  simpa only [hsub, smul_eq_mul] using
    (Finset.sum_range_by_parts (fun n : ℕ => (n : ℂ) ^ (-s)) (twistCoeff χ) (X + 1))

end AHVR.PrimeReconstruction
