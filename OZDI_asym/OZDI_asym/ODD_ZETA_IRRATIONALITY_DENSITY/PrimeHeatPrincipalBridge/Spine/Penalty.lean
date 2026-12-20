import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A finite penalty for perturbing a polynomial multiple

The estimate uses the squared error at the cutoff X = N⁴. The squared
constant 8 is retained before rounding the norm bound to 3. The last
theorem derives all three input bounds from estimates on individual rows.
-/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ} {B : ℝ} {u v : E}

theorem energy_error_sq (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    ((N : ℝ) * (‖u‖ ^ 2 - ‖v‖ ^ 2)) ^ 2 ≤ 8 * B ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum : (‖u‖ + ‖v‖) ^ 2 ≤ 8 * (N : ℝ) * B := by
    nlinarith only [hu, hv, sq_nonneg (‖u‖ - ‖v‖)]
  have hdiff : (N : ℝ) ^ 3 * (‖u‖ - ‖v‖) ^ 2 ≤ B := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hn.le 3)) hd
    rw [← sq_abs (‖u‖ - ‖v‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le u v) 2
  refine le_of_mul_le_mul_left ?_ hn
  calc
    _ = ((N : ℝ) ^ 3 * (‖u‖ - ‖v‖) ^ 2) * (‖u‖ + ‖v‖) ^ 2 := by ring
    _ ≤ B * (8 * (N : ℝ) * B) := mul_le_mul hdiff hsum (sq_nonneg _) hB
    _ = (N : ℝ) * (8 * B ^ 2) := by ring

theorem energy_penalty_tight (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (99/35) / (N : ℝ) * B := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_mul_eq_mul_div, le_div_iff₀ hn, mul_comm _ (N : ℝ)]
  apply (sq_le_sq₀ (mul_nonneg hn.le (abs_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 99/35) hB)).mp
  rw [mul_pow (N : ℝ), sq_abs, ← mul_pow]
  exact (energy_error_sq hN hB hu hv hd).trans (by nlinarith only [sq_nonneg B])

theorem energy_penalty_abs (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ 3 / (N : ℝ) * B := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact (energy_penalty_tight hN hB hu hv hd).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn.le) hB)

theorem energy_penalty (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + 3 / (N : ℝ) * B := by
  have h := (le_abs_self _).trans (energy_penalty_abs hN hB hu hv hd)
  linarith only [h]

/-- The two constant and linear terms cancel exactly in the residuals. -/
theorem residual_cost_error (q₀ : ℂ) (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    |(1 - 2 * q₀.re + ‖u‖ ^ 2) - (1 - 2 * q₀.re + ‖v‖ ^ 2)| ≤
      3 / (N : ℝ) * B := by
  rw [show (1 - 2 * q₀.re + ‖u‖ ^ 2) - (1 - 2 * q₀.re + ‖v‖ ^ 2) =
    ‖u‖ ^ 2 - ‖v‖ ^ 2 by ring]
  exact energy_penalty_abs hN hB hu hv hd

theorem residual_cost_penalty (q₀ : ℂ) (hN : 0 < N) (hB : 0 ≤ B)
    (hu : ‖u‖ ^ 2 ≤ 2 * (N : ℝ) * B) (hv : ‖v‖ ^ 2 ≤ 2 * (N : ℝ) * B)
    (hd : (N : ℝ) ^ 3 * ‖u - v‖ ^ 2 ≤ B) :
    1 - 2 * q₀.re + ‖u‖ ^ 2 ≤ (1 - 2 * q₀.re + ‖v‖ ^ 2) + 3 / (N : ℝ) * B := by
  linarith only [energy_penalty hN hB hu hv hd]

private theorem sum_energy (hN : 0 < N) (w : Fin N → E) :
    ‖∑ i, w i‖ ^ 2 ≤ (N : ℝ) * ∑ i, ‖w i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ w) 2).trans ?_
  let S := ∑ i, ‖w i‖
  have h (i : Fin N) :
      2 * (N : ℝ) * S * ‖w i‖ ≤ (N : ℝ) ^ 2 * ‖w i‖ ^ 2 + S ^ 2 := by
    nlinarith only [sq_nonneg ((N : ℝ) * ‖w i‖ - S)]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  dsimp only [S] at ht
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  linarith only [ht]

variable [NormedSpace ℂ E]

/-- A bound for the synthesis of any N rows satisfying a common squared estimate. -/
theorem row_synthesis_bound (hN : 0 < N) (q : Fin N → ℂ) (w : Fin N → E)
    {a b : ℝ} (ha : 0 ≤ a) (hw : ∀ i, a * ‖w i‖ ^ 2 ≤ b) :
    a * ‖∑ i, q i • w i‖ ^ 2 ≤ (N : ℝ) * b * ∑ i, ‖q i‖ ^ 2 := by
  calc
    _ ≤ a * ((N : ℝ) * ∑ i, ‖q i • w i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (sum_energy hN (fun i => q i • w i)) ha
    _ = (N : ℝ) * ∑ i, a * ‖q i • w i‖ ^ 2 := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ (N : ℝ) * ∑ i, b * ‖q i‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg _)
      intro i _
      rw [norm_smul, mul_pow, mul_comm (‖q i‖ ^ 2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- Use the rows z^i F and z^i F_X with X = N⁴. Keep a strict margin below 3. -/
theorem row_norm_error (hN : 0 < N) (q : Fin N → ℂ) (U V : Fin N → E)
    (hu : ∀ i, ‖U i‖ ^ 2 ≤ 2) (hv : ∀ i, ‖V i‖ ^ 2 ≤ 2)
    (hd : ∀ i, (N : ℝ) ^ 4 * ‖U i - V i‖ ^ 2 ≤ 1) :
    |‖∑ i, q i • U i‖ ^ 2 - ‖∑ i, q i • V i‖ ^ 2| ≤
      (99/35) / (N : ℝ) * ∑ i, ‖q i‖ ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrow (w : Fin N → E) (hw : ∀ i, ‖w i‖ ^ 2 ≤ 2) :
      ‖∑ i, q i • w i‖ ^ 2 ≤ 2 * (N : ℝ) * ∑ i, ‖q i‖ ^ 2 := by
    have h := row_synthesis_bound hN q w (b := 2) (by norm_num : (0 : ℝ) ≤ 1)
      (fun i => by rw [one_mul]; exact hw i)
    simpa only [one_mul, mul_comm (N : ℝ) (2 : ℝ)] using h
  refine energy_penalty_tight hN (Finset.sum_nonneg fun i _ =>
    sq_nonneg ‖q i‖) (hrow U hu) (hrow V hv) ?_
  have h := row_synthesis_bound hN q (fun i => U i - V i) (b := 1)
    (pow_nonneg hn.le 4) hd
  simp only [smul_sub, Finset.sum_sub_distrib, mul_one] at h
  refine le_of_mul_le_mul_left ?_ hn
  rw [← mul_assoc, show (N : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 4 by ring]
  exact h

/-- Use the rows z^i F and z^i F_X with X = N⁴. The common constant
coefficient contributes the same scalar term on both sides. -/
theorem row_residual_penalty (hN : 0 < N) (q : Fin N → ℂ) (U V : Fin N → E)
    (hu : ∀ i, ‖U i‖ ^ 2 ≤ 2) (hv : ∀ i, ‖V i‖ ^ 2 ≤ 2)
    (hd : ∀ i, (N : ℝ) ^ 4 * ‖U i - V i‖ ^ 2 ≤ 1) :
    1 - 2 * (q ⟨0, hN⟩).re + ‖∑ i, q i • U i‖ ^ 2 ≤
      (1 - 2 * (q ⟨0, hN⟩).re + ‖∑ i, q i • V i‖ ^ 2) +
        3 / (N : ℝ) * ∑ i, ‖q i‖ ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := (le_abs_self _).trans (row_norm_error hN q U V hu hv hd)
  have hc : (99/35) / (N : ℝ) * (∑ i, ‖q i‖ ^ 2) ≤
      3 / (N : ℝ) * ∑ i, ‖q i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hn.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h, hc]

end PrimeRadialHeatIsometry.PrincipalBridge
