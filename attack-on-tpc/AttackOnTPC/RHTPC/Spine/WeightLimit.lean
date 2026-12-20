import AttackOnTPC.RHTPC.Spine.WeightError

/-!
# Sublinear error in replacing the harmonic weights

Taking the integer part of the cube root keeps the divisor cutoff valid.
The two harmonic factors cost at most a constant times log²(X + 2).
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC

open Filter

private theorem H_square_log (n : ℕ) (hlog : 1 ≤ Real.log n) :
    H (n^2)^2 ≤ 9 * (Real.log n)^2 := by
  have h0 := divisor_H_nonneg (n^2)
  have h1 : H (n^2) ≤ 3 * Real.log n := by
    rw [H_eq]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_two]
    linarith only [hlog]
  exact (pow_le_pow_left₀ h0 h1 2).trans_eq (by ring)

theorem weight_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |largeLog X - R X| ≤ ε * (X : ℝ) := by
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (3 : ℝ)⁻¹)).bound
    (by positivity : 0 < ε / 144)
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hs.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hX hX2
  let y : ℝ := ↑(X + 2)
  have hy : 1 ≤ y := by
    unfold y
    exact_mod_cast (show 1 ≤ X + 2 by omega)
  obtain ⟨hb, hlog⟩ := hY y (hN.le.trans (Nat.cast_le.mpr (by omega : N ≤ X + 2)))
  let t := y ^ ((3 : ℝ)⁻¹)
  have ht : 1 ≤ t := Real.one_le_rpow hy (by norm_num)
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  change ‖Real.log y ^ (2 : ℝ)‖ ≤ ε / 144 * ‖t‖ at hb
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg ht0] at hb
  let Z := ⌊t⌋₊
  have hZ : 1 ≤ Z := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using ht
  have hZ1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hlow : t ≤ 2 * (Z : ℝ) := by
    have hu : t < (Z : ℝ) + 1 := Nat.lt_floor_add_one t
    linarith only [hZ1, hu]
  have hcut : Z^3 ≤ X + 2 := by
    have ht3 : t^3 = y := by
      unfold t
      simpa using Real.rpow_inv_natCast_pow (zero_le_one.trans hy) (by decide : (3 : ℕ) ≠ 0)
    have hZ3 : (Z : ℝ)^3 ≤ y :=
      (pow_le_pow_left₀ (Nat.cast_nonneg Z) (Nat.floor_le ht0) 3).trans_eq ht3
    unfold y at hZ3
    exact_mod_cast hZ3
  have hfactor : (4 / (Z : ℝ)) * H ((X+2)^2)^2 ≤ ε / 2 := by
    have hm : H ((X+2)^2)^2 ≤ 9 * (Real.log y)^2 := H_square_log (X+2) hlog
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (zero_lt_one.trans_le hZ1)).mpr
    linarith only [hm, hb, mul_le_mul_of_nonneg_left hlow hε.le]
  calc
    _ ≤ _ := weight_error_bound X Z hZ hcut
    _ = (4 / (Z : ℝ)) * H ((X+2)^2)^2 * ((X : ℝ) + 2) := by ring
    _ ≤ ε / 2 * ((X : ℝ) + 2) := mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ ≤ _ := by
      have h2 : (2 : ℝ) ≤ X := by exact_mod_cast hX2
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h2)]

end AttackOnTPC.RHTPC
