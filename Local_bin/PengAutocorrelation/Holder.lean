import Mathlib

/-!
The scalar estimate in the walk window. We write the three-halves power of a
nonnegative real `x` as `x * Real.sqrt x`. Two Cauchy–Schwarz inequalities
give the cubed form of Hölder without introducing any fractional powers.
-/

namespace Peng
open Finset

/-- Finite Hölder for the conjugate exponents 3/2 and 3. -/
theorem holder_three_halves {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    (∑ i ∈ s, x i * y i) ^ 3 ≤
      (∑ i ∈ s, x i * Real.sqrt (x i)) ^ 2 * ∑ i ∈ s, y i ^ 3 := by
  let S := ∑ i ∈ s, x i * y i
  let A := ∑ i ∈ s, x i * Real.sqrt (x i)
  let U := ∑ i ∈ s, Real.sqrt (x i) * y i ^ 2
  let V := ∑ i ∈ s, y i ^ 3
  have hxy : ∀ i ∈ s, 0 ≤ x i * y i := fun i hi => mul_nonneg (hx i hi) (hy i hi)
  have hu : ∀ i ∈ s, 0 ≤ Real.sqrt (x i) * y i ^ 2 :=
    fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hv : ∀ i ∈ s, 0 ≤ y i ^ 3 := fun i hi => pow_nonneg (hy i hi) _
  have h₁ : S ^ 2 ≤ A * U := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hx i hi) (Real.sqrt_nonneg (x i))) hu ?_
    intro i hi
    apply le_of_eq
    calc
      _ = x i * Real.sqrt (x i) ^ 2 * y i ^ 2 := by rw [Real.sq_sqrt (hx i hi)]; ring
      _ = _ := by ring
  have h₂ : U ^ 2 ≤ S * V := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hxy hv ?_
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hx i hi)]
    exact le_of_eq (by ring)
  change S ^ 3 ≤ A ^ 2 * V
  rcases (show 0 ≤ S from sum_nonneg hxy).eq_or_lt with hS | hS
  · rw [← hS, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg hv)
  apply le_of_mul_le_mul_of_pos_right _ hS
  calc
    S ^ 3 * S = (S ^ 2) ^ 2 := by ring
    _ ≤ (A * U) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ = A ^ 2 * U ^ 2 := mul_pow _ _ _
    _ ≤ A ^ 2 * (S * V) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = A ^ 2 * V * S := by ring

/-- Weighted AM-GM in the scale used to integrate the walk windows. -/
theorem window_amgm {D J z : ℝ} (hD : 0 ≤ D) (hJ : 0 ≤ J) (hz : 0 < z) :
    D * J ^ 2 ≤ ((z ^ 2 * D + 2 * J / z) / 3) ^ 3 := by
  have ham (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a * b ^ 2 ≤ ((a + 2 * b) / 3) ^ 3 := by
    have h : 0 ≤ (a - b) ^ 2 * (a + 8 * b) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith only [h]
  calc
    D * J ^ 2 = (z ^ 2 * D) * (J / z) ^ 2 := by field_simp
    _ ≤ ((z ^ 2 * D + 2 * (J / z)) / 3) ^ 3 :=
      ham _ _ (by positivity) (by positivity)
    _ = _ := by rw [mul_div_assoc]

/-- The window estimate for any upper mass factor `W`. No division by the
walk mass `Y` is used, so an empty window is included. -/
theorem holder_window_of_mass {ι : Type*} (s : Finset ι) (Q T : ι → ℝ)
    {Y W γ D J B z : ℝ}
    (hY : 0 ≤ Y) (hQ : ∀ i ∈ s, 0 ≤ Q i) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hz : 0 < z)
    (hwalk : (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ≤ W * Real.sqrt D)
    (hshift : (∑ i ∈ s, T i ^ 3) ≤ γ * J ^ 2)
    (hscale : B ^ 3 = γ * W ^ 2) :
    Y * (∑ i ∈ s, Q i * T i) ≤ B * (z ^ 2 * D + 2 * J / z) / 3 := by
  have hX : ∀ i ∈ s, 0 ≤ Y * Q i := fun i hi => mul_nonneg hY (hQ i hi)
  have hmass : 0 ≤ ∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i) :=
    sum_nonneg fun i hi => mul_nonneg (hX i hi) (Real.sqrt_nonneg _)
  have hcube : 0 ≤ ∑ i ∈ s, T i ^ 3 :=
    sum_nonneg fun i hi => pow_nonneg (hT i hi) _
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  calc
    (Y * (∑ i ∈ s, Q i * T i)) ^ 3 = (∑ i ∈ s, (Y * Q i) * T i) ^ 3 := by
      simp only [mul_sum, mul_assoc]
    _ ≤ (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ^ 2 * (∑ i ∈ s, T i ^ 3) :=
      holder_three_halves s (fun i => Y * Q i) T hX hT
    _ ≤ (W * Real.sqrt D) ^ 2 * (γ * J ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ hmass hwalk 2) hshift hcube (sq_nonneg _)
    _ = B ^ 3 * (D * J ^ 2) := by rw [mul_pow, Real.sq_sqrt hD, hscale]; ring
    _ ≤ B ^ 3 * ((z ^ 2 * D + 2 * J / z) / 3) ^ 3 :=
      mul_le_mul_of_nonneg_left (window_amgm hD hJ hz) (pow_nonneg hB _)
    _ = _ := by rw [← mul_pow, ← mul_div_assoc]

/-- Peng's window estimate with the explicit finite sum of walk weights. -/
theorem holder_window {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (Q T : ι → ℝ) (w : κ → ℝ) {Y γ D J B z : ℝ}
    (hY : 0 ≤ Y) (hQ : ∀ i ∈ s, 0 ≤ Q i) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hD : 0 ≤ D) (hJ : 0 ≤ J) (hB : 0 ≤ B) (hz : 0 < z)
    (hwalk : (∑ i ∈ s, (Y * Q i) * Real.sqrt (Y * Q i)) ≤
      (∑ j ∈ t, w j * Real.sqrt (w j)) * Real.sqrt D)
    (hshift : (∑ i ∈ s, T i ^ 3) ≤ γ * J ^ 2)
    (hscale : B ^ 3 = γ * (∑ j ∈ t, w j * Real.sqrt (w j)) ^ 2) :
    Y * (∑ i ∈ s, Q i * T i) ≤ B * (z ^ 2 * D + 2 * J / z) / 3 :=
  holder_window_of_mass s Q T hY hQ hT hD hJ hB hz hwalk hshift hscale

end Peng
