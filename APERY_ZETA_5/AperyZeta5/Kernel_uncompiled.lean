import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-! APERY_ZETA_5 / AZ01. Prepared, uncompiled. -/

open Finset
open scoped BigOperators

namespace AperyZeta5

noncomputable section

def numerator (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ range n, (z - ((j : ℂ) + 1))

def baseDen (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ range (n + 1), (z + (j : ℂ))

def tailDen (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ range n, (z + (n : ℂ) + (j : ℂ) + 1)

def aperyKernel (n : ℕ) (z : ℂ) : ℂ :=
  numerator n z ^ 2 / baseDen n z ^ 2

def extensionMultiplier (n : ℕ) (z : ℂ) : ℂ :=
  (Nat.choose (2 * n) n : ℂ) ^ 2 *
    (numerator n z ^ 2 / tailDen n z ^ 2)

/-- Quartic zeros, double poles at 0,-1,...,-2n. Totalized at poles. -/
def extendedKernel (n : ℕ) (z : ℂ) : ℂ :=
  ((Nat.choose (2 * n) n : ℂ) ^ 2 * numerator n z ^ 4) /
    (baseDen n z * tailDen n z) ^ 2

theorem kernel_shift (n : ℕ) (z : ℂ) :
    extensionMultiplier n z * aperyKernel n z = extendedKernel n z := by
  unfold extensionMultiplier aperyKernel extendedKernel
  rw [mul_assoc, div_mul_div_comm, ← mul_div_assoc, mul_pow]
  rw [mul_comm (tailDen n z ^ 2) (baseDen n z ^ 2)]
  congr 1 <;> ring

def thirdDerivative (n : ℕ) : ℂ → ℂ :=
  deriv (deriv (deriv (extendedKernel n)))

def seriesValue (n : ℕ) : ℝ :=
  -(1 / 24 : ℝ) * (∑' l : ℕ, thirdDerivative n ((l : ℂ) + 1)).re

end

end AperyZeta5
