import OZDI_asym.DensityOne.Envelope
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-! Absorb the factorial, coefficient and denominator losses of a pivot minor. -/

noncomputable section
namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem cramer_exponent {s T g U : ℝ} (hs : 8 ≤ s) (hu : 1 ≤ U)
    (ht0 : 0 ≤ T) (ht : T ≤ U) (hg : g ≤ s ^ 2) :
    2 * s + g * (2 * s) + g * U + g * (2 * T * s) ≤ U * s ^ 4 := by
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hu0 : 0 ≤ U := zero_le_one.trans hu
  have hsq : s ^ 2 ≤ s ^ 2 * U := le_mul_of_one_le_right (sq_nonneg _) hu
  have hsq1 : 1 ≤ s ^ 2 * U := (one_le_pow₀ hs1).trans hsq
  have h₁ : 2 * s ≤ s ^ 2 * U * (2 * s) := le_mul_of_one_le_left (by positivity) hsq1
  have h₂ : g * (2 * s) ≤ s ^ 2 * U * (2 * s) :=
    mul_le_mul_of_nonneg_right (hg.trans hsq) (by positivity)
  have h₃ : g * U ≤ s ^ 3 * U :=
    mul_le_mul_of_nonneg_right (hg.trans (pow_le_pow_right₀ hs1 (by decide : 2 ≤ 3))) hu0
  have h₄ : g * (2 * T * s) ≤ s ^ 2 * (2 * U * s) :=
    mul_le_mul hg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) hs0)
      (by positivity) (sq_nonneg _)
  have h₅ : 7 * (U * s ^ 3) ≤ s * (U * s ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith only [h₁, h₂, h₃, h₄, h₅]

/-- Bounding the bases before exponentiation also covers g = 0 or H = 0. -/
theorem cramer_cost {s T g D : ℕ} {U H : ℝ} (hs : 8 ≤ s) (hu : 1 ≤ U)
    (ht : (T : ℝ) ≤ U) (hg : g ≤ s ^ 2) (hd : D ≤ s ^ (2 * T))
    (hh : 0 ≤ H) (hH : H ≤ Real.exp U) :
    (g : ℝ) * (Nat.factorial g : ℝ) * H ^ g * (D : ℝ) ^ g ≤
      Real.exp (U * (s : ℝ) ^ 4) := by
  have hs' : 8 ≤ (s : ℝ) := by exact_mod_cast hs
  have hg' : (g : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hg
  have hd' : (D : ℝ) ≤ (s : ℝ) ^ (2 * T) := by exact_mod_cast hd
  have hbase : (s : ℝ) ≤ Real.exp s := by linarith [Real.add_one_le_exp (s : ℝ)]
  have he : (g : ℝ) ≤ Real.exp (2 * (s : ℝ)) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg s) hbase 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at h
    exact hg'.trans h
  have hf : (Nat.factorial g : ℝ) ≤ Real.exp ((g : ℝ) * (2 * (s : ℝ))) := by
    have h : (Nat.factorial g : ℝ) ≤ (g : ℝ) ^ g := by
      exact_mod_cast Nat.factorial_le_pow g
    rw [Real.exp_nat_mul]
    exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg g) he g)
  have hcoef : H ^ g ≤ Real.exp ((g : ℝ) * U) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hh hH g
  have hden : (D : ℝ) ^ g ≤ Real.exp ((g : ℝ) * (2 * (T : ℝ) * (s : ℝ))) := by
    have h := hd'.trans (pow_le_pow_left₀ (Nat.cast_nonneg s) hbase (2 * T))
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat] at h
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg D) h g
  refine (mul_le_mul (mul_le_mul (mul_le_mul he hf (by positivity) (by positivity))
    hcoef (by positivity) (by positivity)) hden (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_monotone (cramer_exponent hs' hu (Nat.cast_nonneg T) ht hg')

end Secondgen.Admission.OZDIAsym.DensityOne

end
