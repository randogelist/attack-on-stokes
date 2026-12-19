import PreLean.Spine.Admission.PAHVRBRCentered

/-!
# The centered value at the scale of the third Dirichlet term

The terms at 1 and 2 cancel in the centered polynomial. After dividing
by the scale of the term at 3, the remaining bases are at most 9/16.
This controls the error even after multiplication by the binomial
growth factor `(5 / 4) ^ N`.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

private def brDifferenceAtom (k n : ℕ) : ℂ :=
  (GP.weight n : ℂ) * (point n : ℂ) ^ k

private theorem brDifferenceJet_split (k N : ℕ) (hN : 3 ≤ (4 : ℕ) ^ N) :
    MvPolynomial.aeval (ahvrExplicitInput N) (brCentered k) / (4 / 9 : ℂ) ^ k - 8 / 27 =
      8 * ((9 : ℂ) ^ k * ∑ n ∈ Finset.range (4 ^ N) \ Finset.range 3,
        brDifferenceAtom k n) := by
  have he : ahvrExplicitInput N (k, 0) =
      ∑ n ∈ Finset.range (4 ^ N), brDifferenceAtom k n := by
    unfold ahvrExplicitInput ahvrJetPartial
    apply Finset.sum_congr rfl
    intro n _
    change ((GP.weight n * GP.feature k 0 n : ℝ) : ℂ) = _
    rw [brDifferenceAtom, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold GP.feature point
    rw [div_pow, one_pow, ← pow_mul, pow_zero]
  have hzero : brDifferenceAtom k 0 = 1 := by simp [brDifferenceAtom, GP.weight, point]
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hone : (4 : ℂ) ^ k * brDifferenceAtom k 1 = 1 / 8 := by
    have hw : (GP.weight 1 : ℂ) = 1 / 8 := by norm_num [GP.weight]
    have hx : (point 1 : ℂ) = (4 : ℂ)⁻¹ := by norm_num [point]
    rw [brDifferenceAtom, hw, hx, inv_pow, mul_left_comm, mul_inv_cancel₀ h4, mul_one]
  have htwo : (9 : ℂ) ^ k * brDifferenceAtom k 2 = 1 / 27 := by
    have hw : (GP.weight 2 : ℂ) = 1 / 27 := by norm_num [GP.weight]
    have hx : (point 2 : ℂ) = (9 : ℂ)⁻¹ := by norm_num [point]
    have h9 : (9 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [brDifferenceAtom, hw, hx, inv_pow, mul_left_comm, mul_inv_cancel₀ h9, mul_one]
  have htail : (4 : ℂ) ^ k * (ahvrExplicitInput N (k, 0) - 1) - 1 / 8 =
      (4 : ℂ) ^ k * ((∑ n ∈ Finset.range (4 ^ N) \ Finset.range 3,
        brDifferenceAtom k n) + brDifferenceAtom k 2) := by
    rw [he, ← Finset.sum_sdiff (Finset.range_mono hN), Finset.sum_range_succ _ 2,
      Finset.sum_range_succ _ 1, Finset.sum_range_one, hzero, ← hone]
    ring
  have hdiv (s : ℂ) : (4 : ℂ) ^ k * s / (4 / 9 : ℂ) ^ k = (9 : ℂ) ^ k * s := by
    rw [div_pow, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ h4, mul_comm]
  rw [brCentered_eval, htail, mul_div_assoc, hdiv, mul_add, htwo]
  ring

private theorem brDifferenceAtom_bound {k N n : ℕ} (hk : N ≤ k) (hn : 3 ≤ n) :
    ‖(5 / 4 : ℂ) ^ N * ((9 : ℂ) ^ k * brDifferenceAtom k n)‖ ≤
      ‖(GP.weight n : ℂ)‖ * (45 / 64 : ℝ) ^ N := by
  have hx : 9 * point n ≤ 9 / 16 := by
    calc
      _ ≤ 9 * point 3 := mul_le_mul_of_nonneg_left (point_strictAnti.antitone hn) (by norm_num)
      _ = _ := by norm_num [point]
  have hpow : (9 * point n) ^ k ≤ (9 / 16 : ℝ) ^ N :=
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (point_mem n).1) hx k).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
  simp only [brDifferenceAtom, norm_mul, norm_pow, norm_div, Complex.norm_ofNat,
    Complex.norm_of_nonneg (point_mem n).1]
  calc
    _ = ‖(GP.weight n : ℂ)‖ * ((5 / 4 : ℝ) ^ N * (9 * point n) ^ k) := by
      rw [mul_pow]
      ring
    _ ≤ ‖(GP.weight n : ℂ)‖ * ((5 / 4 : ℝ) ^ N * (9 / 16) ^ N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg _)
    _ = _ := by rw [← mul_pow, show (5 / 4 : ℝ) * (9 / 16) = 45 / 64 by norm_num]

theorem brDifferenceJet_limit (k : ℕ → ℕ) (hk : ∀ᶠ N in atTop, N ≤ k N) :
    Tendsto (fun N => (5 / 4 : ℂ) ^ N *
      (MvPolynomial.aeval (ahvrExplicitInput N) (brCentered (k N)) /
        (4 / 9 : ℂ) ^ (k N) - 8 / 27)) atTop (𝓝 0) := by
  have hw : Summable (fun n => ‖(GP.weight n : ℂ)‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (oddZeta_weight_hasSum 0).summable
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 45 / 64) (by norm_num)).const_mul (∑' n, ‖(GP.weight n : ℂ)‖)
  rw [mul_zero] at ht
  let S (N : ℕ) := Finset.range (4 ^ N) \ Finset.range 3
  have htail : Tendsto (fun N : ℕ => ∑ n ∈ S N, (5 / 4 : ℂ) ^ N *
      ((9 : ℂ) ^ (k N) * brDifferenceAtom (k N) n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hk] with N hN
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ S N, ‖(GP.weight n : ℂ)‖ * (45 / 64 : ℝ) ^ N := by
        apply Finset.sum_le_sum
        intro n hn
        exact brDifferenceAtom_bound hN (le_of_not_gt fun h =>
          (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h))
      _ = (∑ n ∈ S N, ‖(GP.weight n : ℂ)‖) * (45 / 64 : ℝ) ^ N := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hw.sum_le_tsum (S N) (fun _ _ => norm_nonneg _))
        (by positivity)
  have hcut : ∀ᶠ N : ℕ in atTop, 3 ≤ (4 : ℕ) ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4 : ℕ))).eventually_ge_atTop 3
  have hlim := htail.const_mul (8 : ℂ)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hcut] with N hN
  rw [brDifferenceJet_split (k N) N hN, ← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]

end Secondgen.Admission
