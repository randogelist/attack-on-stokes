import PreLean.Spine.Admission.PAHVRBRPreservation
import PreLean.Spine.Admission.PAHVRBRLimit

/-!
# Moving odd-zeta coordinates at a finite cutoff

After the first two Dirichlet terms, every remaining base is at most
`1 / 9`. For `k ≥ N` this bounds the scaled tail by a constant times
`(8 / 9) ^ N`, independently of the size of the finite cutoff.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

private def brValueTerm (k n : ℕ) : ℂ :=
  (GP.weight n : ℂ) * (point n : ℂ) ^ k

private theorem brDiagonalJet_split (k N : ℕ) (hN : 2 ≤ (4 : ℕ) ^ N) :
    (2 : ℂ) ^ N * ((4 : ℂ) ^ k * (ahvrExplicitInput N (k, 0) - 1) - 1 / 8) =
      ∑ n ∈ Finset.range (4 ^ N) \ Finset.range 2,
        (2 : ℂ) ^ N * ((4 : ℂ) ^ k * brValueTerm k n) := by
  have he : ahvrExplicitInput N (k, 0) = ∑ n ∈ Finset.range (4 ^ N), brValueTerm k n := by
    unfold ahvrExplicitInput ahvrJetPartial
    apply Finset.sum_congr rfl
    intro n _
    change ((GP.weight n * GP.feature k 0 n : ℝ) : ℂ) = _
    rw [brValueTerm, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold GP.feature point
    rw [div_pow, one_pow, ← pow_mul, pow_zero]
  have hzero : brValueTerm k 0 = 1 := by simp [brValueTerm, GP.weight, point]
  have hone : (4 : ℂ) ^ k * brValueTerm k 1 = 1 / 8 := by
    have hw : (GP.weight 1 : ℂ) = 1 / 8 := by norm_num [GP.weight]
    have hx : (point 1 : ℂ) = (4 : ℂ)⁻¹ := by norm_num [point]
    have hn : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [brValueTerm, hw, hx, inv_pow, mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  rw [he, ← Finset.sum_sdiff (Finset.range_mono hN), Finset.sum_range_succ _ 1,
    Finset.sum_range_one, hzero, ← hone, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem brDiagonalTerm_bound {k N n : ℕ} (hk : N ≤ k) (hn : 2 ≤ n) :
    ‖(2 : ℂ) ^ N * ((4 : ℂ) ^ k * brValueTerm k n)‖ ≤
      ‖(GP.weight n : ℂ)‖ * (8 / 9 : ℝ) ^ N := by
  have hx : 4 * point n ≤ 4 / 9 := by
    calc
      _ ≤ 4 * point 2 := mul_le_mul_of_nonneg_left (point_strictAnti.antitone hn) (by norm_num)
      _ = _ := by norm_num [point]
  have hpow : (4 * point n) ^ k ≤ (4 / 9 : ℝ) ^ N :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (point_mem n).1) hx k).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
  simp only [brValueTerm, norm_mul, norm_pow, Complex.norm_ofNat,
    Complex.norm_of_nonneg (point_mem n).1]
  calc
    _ = ‖(GP.weight n : ℂ)‖ * ((2 : ℝ) ^ N * (4 * point n) ^ k) := by
      rw [mul_pow]
      ring
    _ ≤ ‖(GP.weight n : ℂ)‖ * ((2 : ℝ) ^ N * (4 / 9) ^ N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
    _ = _ := by rw [← mul_pow]; norm_num

theorem brDiagonalJet_limit (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N : ℕ => (2 : ℂ) ^ N *
      ((4 : ℂ) ^ (k N) * (ahvrExplicitInput N (k N, 0) - 1) - 1 / 8)) atTop (𝓝 0) := by
  have hw : Summable (fun n => ‖(GP.weight n : ℂ)‖) := by
    apply summable_norm_iff.mpr
    simpa only [GP.feature, mul_zero, pow_zero, div_one, mul_one] using
      (shiftedJet_hasSum 0 (0, 0)).summable
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 8 / 9) (by norm_num)).const_mul (∑' n, ‖(GP.weight n : ℂ)‖)
  rw [mul_zero] at ht
  have hcut : ∀ᶠ N : ℕ in atTop, 2 ≤ (4 : ℕ) ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).eventually_ge_atTop 2
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hk, hcut] with N hN hM
  rw [brDiagonalJet_split (k N) N hM]
  let S := Finset.range (4 ^ N) \ Finset.range 2
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ S, ‖(GP.weight n : ℂ)‖ * (8 / 9 : ℝ) ^ N := by
      apply Finset.sum_le_sum
      intro n hn
      exact brDiagonalTerm_bound hN (le_of_not_gt fun h =>
        (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h))
    _ = (∑ n ∈ S, ‖(GP.weight n : ℂ)‖) * (8 / 9 : ℝ) ^ N := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hw.sum_le_tsum S (fun _ _ => norm_nonneg _))
      (by positivity)

end Secondgen.Admission
