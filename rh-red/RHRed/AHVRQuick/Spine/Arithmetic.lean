import RHRed.Radial

/-!
The coefficient of a finite AHVR prime sum is χ(n) Λ(n).
Project at 1 mod M before inserting a radial weight. No analytic continuation,
pole subtraction or primitive-character estimate enters this calculation.
-/

noncomputable section

namespace RHRed.AHVRQuick

open ArithmeticFunction Finset Real

variable (d M : ℕ) [Fact d.Prime] [NeZero M]

def twistTerm (χ : DirichletCharacter ℂ M) (n : ℕ) : ℂ :=
  χ (n : ZMod M) * (ArithmeticFunction.vonMangoldt n : ℂ)

/-- Orthogonality needs all characters of the given level, including induced ones. -/
def projected (n : ℕ) : ℝ :=
  (((M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, twistTerm M χ n) *
    ((1 - (chiK d n : ℝ) : ℝ) : ℂ)).re

theorem projected_eq (n : ℕ) : projected d M n = lambdaClass d M n := by
  have hc : ((M.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ M, twistTerm M χ n) =
      (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod M) n : ℂ) := by
    rw [ArithmeticFunction.vonMangoldt.residueClass_apply
      (isUnit_one : IsUnit (1 : ZMod M))]
    simp only [ZMod.inv_one M, map_one, one_mul, twistTerm]
  unfold projected
  simp only [hc, ← Complex.ofReal_mul, Complex.ofReal_re, lambdaClass]

def green (A : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  ((A : ℝ) / n - A / x)⁺ / A

/-- Two cutoffs with the same finite support. No log derivative occurs. -/
def shell (A : ℕ) (x y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 A, projected d M n * (green A x n - green A y n)) -
    (log x - log y) / M.totient

/-- The level-one correction on all tops. -/
def baseRow (A : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 A, projected d 1 n * green A y n) -
    log y + 1 + chowlaSelbergConst d

theorem shell_eq {A : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxA : x ≤ A) (hyA : y ≤ A) :
    shell d M A x y = primeError d M x - primeError d M y := by
  rw [RHRed.Radial.primeError_eq_sum A hx hxA, RHRed.Radial.primeError_eq_sum A hy hyA]
  simp only [shell, projected_eq, mul_sub, sum_sub_distrib, green, ← mul_div_assoc]
  ring

theorem baseRow_eq {A : ℕ} {y : ℝ} (hy : 0 < y) (hyA : y ≤ A) :
    baseRow d A y = primeError d 1 y := by
  rw [RHRed.Radial.primeError_eq_sum A hy hyA, re_logDerivMean_one]
  simp only [baseRow, projected_eq, green, ← mul_div_assoc, Nat.totient_one,
    Nat.cast_one, div_one]
  ring

theorem shell_independent {A B : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxA : x ≤ A) (hyA : y ≤ A) (hxB : x ≤ B) (hyB : y ≤ B) :
    shell d M A x y = shell d M B x y := by
  rw [shell_eq d M hx hy hxA hyA, shell_eq d M hx hy hxB hyB]

end RHRed.AHVRQuick
