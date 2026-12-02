import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.Basic

/-! Prime-power coefficients and finite Abel summation. -/

noncomputable section

namespace AHVR.PrimeReconstruction

def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem twistCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    twistCoeff χ 0 = 0 := by simp [twistCoeff]

theorem twistCoeff_eq_zero_of_not_isPrimePow {q n : ℕ} (χ : DirichletCharacter ℂ q)
    (hn : ¬ IsPrimePow n) : twistCoeff χ n = 0 := by
  simp [twistCoeff, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

def primeSum {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (X + 1), LSeries.term (twistCoeff χ) s n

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
