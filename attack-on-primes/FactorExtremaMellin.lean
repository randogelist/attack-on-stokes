import FactorExtrema
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Mellin reflection of factor extrema

The natural analytical coordinate of the divisor lattice is logarithmic:

  w_s(d) = exp (-s log d) = d^{-s}.

Divisor complementation `d ↦ n / d` gives an exact finite functional equation
for the divisor Mellin polynomial.  Removing the trivial divisor `1` on the
minimum side corresponds exactly to removing the trivial divisor `n` on the
maximum-proper side.  Their kernels differ only by a separable positive gauge.

This file is universal in `n` and contains no selected numerical example.
Prepared source is not a native work pass or final certification claim.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace FactorExtrema
namespace Mellin

/-- Mellin feature of one divisor. -/
def divisorWeight (s : ℝ) (d : ℕ) : ℝ :=
  Real.exp (-s * Real.log (d : ℝ))

/-- Full divisor Mellin polynomial. -/
def divisorMellin (n : ℕ) (s : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, divisorWeight s d

/-- Mellin polynomial after deleting the trivial least divisor `1`. -/
def nontrivialDivisorMellin (n : ℕ) (s : ℝ) : ℝ :=
  divisorMellin n s - 1

/-- Positive-power Mellin polynomial after deleting the trivial greatest
factor `n`. -/
def properDivisorMellin (n : ℕ) (s : ℝ) : ℝ :=
  divisorMellin n (-s) - Real.exp (s * Real.log (n : ℝ))

/-- Reflection-centered divisor Mellin polynomial. -/
def centeredDivisorMellin (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp ((s / 2) * Real.log (n : ℝ)) * divisorMellin n s

/-- Kernel selecting the least nontrivial divisor as the low-temperature
endpoint. -/
def minFactorKernel (n : ℕ) (s t : ℝ) : ℝ :=
  nontrivialDivisorMellin n (s + t)

/-- Kernel selecting the greatest proper divisor as the high-power endpoint. -/
def maxProperFactorKernel (n : ℕ) (s t : ℝ) : ℝ :=
  properDivisorMellin n (s + t)

/-- Logarithmic complement identity on the divisor lattice. -/
theorem log_divisor_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) :
    Real.log (((n / d : ℕ) : ℝ)) =
      Real.log (n : ℝ) - Real.log (d : ℝ) := by
  have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hqpos : 0 < n / d :=
    Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
  have hmulNat : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have hmulReal :
      (d : ℝ) * (((n / d : ℕ) : ℝ)) = (n : ℝ) := by
    exact_mod_cast hmulNat
  have hlogmul :
      Real.log (n : ℝ) =
        Real.log (d : ℝ) + Real.log (((n / d : ℕ) : ℝ)) := by
    calc
      Real.log (n : ℝ) =
          Real.log ((d : ℝ) * (((n / d : ℕ) : ℝ))) := by
            rw [hmulReal]
      _ = Real.log (d : ℝ) + Real.log (((n / d : ℕ) : ℝ)) :=
        Real.log_mul (by exact_mod_cast hdpos.ne')
          (by exact_mod_cast hqpos.ne')
  linarith

/-- One Mellin feature transforms by the exact divisor-complement gauge. -/
theorem divisorWeight_complement {n d : ℕ} (hn : 0 < n)
    (hd : d ∈ n.divisors) (s : ℝ) :
    divisorWeight (-s) (n / d) =
      Real.exp (s * Real.log (n : ℝ)) * divisorWeight s d := by
  unfold divisorWeight
  rw [log_divisor_complement hn hd, ← Real.exp_add]
  congr 1
  ring

/-- Exact divisor Mellin functional equation. -/
theorem DIVISOR_MELLIN_REFLECTION {n : ℕ} (hn : 0 < n) (s : ℝ) :
    divisorMellin n (-s) =
      Real.exp (s * Real.log (n : ℝ)) * divisorMellin n s := by
  calc
    divisorMellin n (-s) =
        ∑ d ∈ n.divisors, divisorWeight (-s) (n / d) := by
      symm
      simpa [divisorMellin] using
        (Nat.sum_div_divisors n (divisorWeight (-s)))
    _ = ∑ d ∈ n.divisors,
        Real.exp (s * Real.log (n : ℝ)) * divisorWeight s d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact divisorWeight_complement hn hd s
    _ = Real.exp (s * Real.log (n : ℝ)) * divisorMellin n s := by
      rw [divisorMellin, Finset.mul_sum]

/-- Centering at one half of `log n` makes the Mellin polynomial even. -/
theorem CENTERED_DIVISOR_MELLIN_EVEN {n : ℕ} (hn : 0 < n) (s : ℝ) :
    centeredDivisorMellin n (-s) = centeredDivisorMellin n s := by
  unfold centeredDivisorMellin
  rw [DIVISOR_MELLIN_REFLECTION hn s, ← mul_assoc, ← Real.exp_add]
  congr 1
  ring

/-- Removing `1` on one side and `n` on the reflected side preserves the
functional equation exactly. -/
theorem PROPER_NONTRIVIAL_MELLIN_DUALITY {n : ℕ} (hn : 0 < n) (s : ℝ) :
    properDivisorMellin n s =
      Real.exp (s * Real.log (n : ℝ)) * nontrivialDivisorMellin n s := by
  unfold properDivisorMellin nontrivialDivisorMellin
  rw [DIVISOR_MELLIN_REFLECTION hn s]
  ring

/-- The max-proper kernel is a diagonal gauge transform of the min-factor
kernel. -/
theorem MAX_PROPER_MIN_FACTOR_KERNEL_GAUGE {n : ℕ} (hn : 0 < n)
    (s t : ℝ) :
    maxProperFactorKernel n s t =
      Real.exp (s * Real.log (n : ℝ)) *
        Real.exp (t * Real.log (n : ℝ)) * minFactorKernel n s t := by
  calc
    maxProperFactorKernel n s t =
        Real.exp ((s + t) * Real.log (n : ℝ)) *
          nontrivialDivisorMellin n (s + t) := by
      exact PROPER_NONTRIVIAL_MELLIN_DUALITY hn (s + t)
    _ = Real.exp (s * Real.log (n : ℝ)) *
        Real.exp (t * Real.log (n : ℝ)) * minFactorKernel n s t := by
      rw [show (s + t) * Real.log (n : ℝ) =
          s * Real.log (n : ℝ) + t * Real.log (n : ℝ) by ring,
        Real.exp_add]
      rfl

/-- Pointwise gauge factor relating the two kernels. -/
def complementGauge (n : ℕ) (s : ℝ) : ℝ :=
  Real.exp (s * Real.log (n : ℝ))

/-- The gauge is strictly positive. -/
theorem complementGauge_pos (n : ℕ) (s : ℝ) :
    0 < complementGauge n s :=
  Real.exp_pos _

/-- Bundled exact min/max-proper analytical duality. -/
def MellinExtremaDuality (n : ℕ) : Prop :=
  (∀ s, divisorMellin n (-s) = complementGauge n s * divisorMellin n s) ∧
  (∀ s, properDivisorMellin n s =
    complementGauge n s * nontrivialDivisorMellin n s) ∧
  (∀ s t, maxProperFactorKernel n s t =
    complementGauge n s * complementGauge n t * minFactorKernel n s t)

/-- Universal Mellin duality for every positive integer. -/
theorem MELLIN_EXTREMA_DUALITY {n : ℕ} (hn : 0 < n) :
    MellinExtremaDuality n := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact DIVISOR_MELLIN_REFLECTION hn s
  · intro s
    exact PROPER_NONTRIVIAL_MELLIN_DUALITY hn s
  · intro s t
    exact MAX_PROPER_MIN_FACTOR_KERNEL_GAUGE hn s t

end Mellin
end FactorExtrema
