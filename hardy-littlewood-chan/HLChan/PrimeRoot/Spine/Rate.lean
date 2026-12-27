import HLChan.PrimeRoot.Spine.Calibration

/-!
Quantitative recovery of an unnormalized center from one dyadic
step bound and its qualitative normalization at infinity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open MasterPackage.HardyLittlewood.Composite194
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.PrimeRoot

private def rateScale (δ : ℝ) (t : ℕ) :=
  (((t : ℝ) ^ 2) ^ (1 + δ)) / ((t : ℝ) ^ 2) ^ 2

private def rateRatio (δ : ℝ) := (4 : ℝ) ^ (1 + δ) / 16

private theorem scale_double (δ : ℝ) (t : ℕ) :
    rateScale δ (2 * t) = rateRatio δ * rateScale δ t := by
  unfold rateScale rateRatio
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow (2 : ℝ) (t : ℝ) 2,
    show (2 : ℝ) ^ 2 = 4 by norm_num,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)]
  rw [mul_pow (4 : ℝ) _ 2, div_mul_div_comm]
  norm_num

private theorem scale_iterate (δ : ℝ) (t n : ℕ) :
    rateScale δ (2 ^ n * t) = rateRatio δ ^ n * rateScale δ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (2 : ℕ), mul_assoc, scale_double, ih, pow_succ', mul_assoc]

private theorem ratio_lt_one {δ : ℝ} (hd : δ ≤ 1 / 2) : rateRatio δ < 1 := by
  unfold rateRatio
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 16), one_mul]
  calc
    _ < (4 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    _ = 16 := by rw [Real.rpow_two]; norm_num

private theorem divide_step (m : ℕ → ℝ) (t : ℕ) (ht : 1 ≤ t)
    {A δ : ℝ} (h : (m (2 * t) - 4 * m t) ^ 2 ≤ A * ((t : ℝ) ^ 2) ^ (1 + δ)) :
    (m (2 * t) / ((2 * t : ℕ) : ℝ) ^ 2 - m t / (t : ℝ) ^ 2) ^ 2 ≤ A * rateScale δ t := by
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  have he : m (2 * t) / ((2 * t : ℕ) : ℝ) ^ 2 - m t / (t : ℝ) ^ 2 =
      ((m (2 * t) - 4 * m t) / 4) / (t : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    <;> ring
  rw [he, div_pow, rateScale, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ h) (by positivity)
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (by norm_num)

theorem center_rate (m : ℕ → ℝ) {δ A : ℝ} (hd : δ ≤ 1 / 2) (hA : 0 < A)
    (hm : Tendsto (fun t : ℕ => m t / (t : ℝ) ^ 2) atTop (𝓝 1))
    (hstep : ∀ᶠ t : ℕ in atTop,
      (m (2 * t) - 4 * m t) ^ 2 ≤ A * ((t : ℝ) ^ 2) ^ (1 + δ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t : ℕ in atTop,
      (m t - (t : ℝ) ^ 2) ^ 2 ≤ R * ((t : ℝ) ^ 2) ^ (1 + δ) := by
  let ρ := Real.sqrt (rateRatio δ)
  have hr : 0 ≤ ρ := Real.sqrt_nonneg _
  have hr2 : ρ ^ 2 = rateRatio δ := Real.sq_sqrt (by unfold rateRatio; positivity)
  have hr1 : ρ < 1 := by nlinarith only [hr2, ratio_lt_one hd, hr]
  have hden := sub_pos.mpr hr1
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  refine ⟨A / (1 - ρ) ^ 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with t hNt ht
  have hp : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t from ht)
  let E := Real.sqrt (A * rateScale δ t)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hE2 : E ^ 2 = A * rateScale δ t :=
    Real.sq_sqrt (by unfold rateScale; positivity)

  have hu (n : ℕ) :
      |m (2 ^ (n + 1) * t) / ((2 ^ (n + 1) * t : ℕ) : ℝ) ^ 2 -
        m (2 ^ n * t) / ((2 ^ n * t : ℕ) : ℝ) ^ 2| ≤ E * ρ ^ n := by
    have hg : t ≤ 2 ^ n * t := Nat.le_mul_of_pos_left _ (by positivity)
    have h := divide_step m _ (ht.trans hg) (hN _ (hNt.trans hg))
    rw [pow_succ' (2 : ℕ), mul_assoc]
    have hsq : (E * ρ ^ n) ^ 2 = A * rateScale δ (2 ^ n * t) := by
      rw [mul_pow, hE2, ← pow_mul, Nat.mul_comm n 2, pow_mul, hr2, scale_iterate]
      ring
    rw [← hsq] at h
    have hnn := mul_nonneg hE (pow_nonneg hr n)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact h) hnn
  have hlim := dyadic_center_recovery ht hm hE hr hr1 hu
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hlim 2
  rw [sq_abs, div_pow E, hE2, rateScale] at hsq
  calc
    _ = (m t / (t : ℝ) ^ 2 - 1) ^ 2 * ((t : ℝ) ^ 2) ^ 2 := by
      rw [← mul_pow, sub_mul, div_mul_cancel₀ _ (pow_pos hp 2).ne', one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by
      field_simp
      <;> ring)

end MasterPackage.HardyLittlewood.PrimeRoot
