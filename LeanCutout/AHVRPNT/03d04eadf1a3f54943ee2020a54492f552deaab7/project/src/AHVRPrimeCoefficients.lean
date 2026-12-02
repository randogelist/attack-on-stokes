import AHVRPrimeSupport
import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.LSeries.Basic

/-! Prime-power coefficients and finite Abel summation. -/

noncomputable section

namespace AHVR.PrimeReconstruction

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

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
      LSeries.term (twistCoeff χ) s n = (n : ℂ) ^ (-s) * twistCoeff χ n := by
    rw [LSeries.term_def₀ (twistCoeff_zero χ), mul_comm]
  have hsub : X + 1 - 1 = X := by omega
  simp only [primeSum, hterm]
  simpa only [hsub, smul_eq_mul] using
    (Finset.sum_range_by_parts (fun n : ℕ => (n : ℂ) ^ (-s)) (twistCoeff χ) (X + 1))

end AHVR.PrimeReconstruction
