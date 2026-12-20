import Mathlib

/-! Uniform real estimates for the two contributions on the boundary circle.
The multiplier contributes one power to cancel R/s and a further 2B+1
powers to absorb the modulus and leave a factor of 1/√W. -/

namespace RHRedPrimeRootDisc
open Filter

private theorem damped_power (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ m * Real.exp (-u) ≤ (m.factorial : ℝ) := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (x := u) hu m)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u),
    mul_comm (m.factorial : ℝ)]
  exact h

private theorem disc_scale (B : ℕ) {W R : ℝ} (hW : 0 < W)
    (hR : R = (Real.sqrt W)⁻¹) (s : ℝ) :
    W ^ B * (s / R) ^ (2 * B + 1) =
      (2 : ℝ) ^ (2 * B + 1) * (W / 2 * s) ^ (2 * B + 1) / Real.sqrt W := by
  have hr := Real.sqrt_pos.mpr hW
  have hz : s / R * Real.sqrt W = 2 * (W / 2 * s) := by
    rw [hR, div_inv_eq_mul, mul_assoc, ← sq, Real.sq_sqrt hW.le]
    ring
  have hp : Real.sqrt W ^ (2 * B + 1) = W ^ B * Real.sqrt W := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hW.le]
  rw [eq_div_iff hr.ne', ← mul_pow, ← hz, mul_pow, hp]
  ring

private theorem distant_bound (B : ℕ) {C W Q s R t : ℝ} (hC : 0 < C)
    (hW : 0 < W) (hQ : Q ≤ W ^ B) (hR : R = (Real.sqrt W)⁻¹)
    (hs : 0 < s) (ht : 0 ≤ t) (hpow : t ≤ C * (s / R) ^ (2 * B + 1 + 1)) :
    t * (32 * Q * (R / s) * Real.exp (-(W / 2) * s)) ≤
      32 * C * (2 : ℝ) ^ (2 * B + 1) * ((2 * B + 1).factorial : ℝ) / Real.sqrt W := by
  let m := 2 * B + 1
  let u := W / 2 * s
  have hu : 0 ≤ u := by unfold u; positivity
  have hr : 0 < R := by rw [hR]; positivity
  have htR : t * (R / s) ≤ C * (s / R) ^ m := by
    calc
      _ ≤ C * (s / R) ^ (m + 1) * (R / s) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by rw [pow_succ]; field_simp <;> ring
  have hscaled : W ^ B * (s / R) ^ m = (2 : ℝ) ^ m * u ^ m / Real.sqrt W :=
    disc_scale B hW hR s
  calc
    _ = 32 * Real.exp (-u) * (Q * (t * (R / s))) := by
      rw [neg_mul]
      unfold u
      ring
    _ ≤ 32 * Real.exp (-u) * (W ^ B * (C * (s / R) ^ m)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hQ htR (mul_nonneg ht (by positivity)) (pow_nonneg hW.le B))
        (by positivity)
    _ = 32 * C * (W ^ B * (s / R) ^ m) * Real.exp (-u) := by ring
    _ = (32 * C * (2 : ℝ) ^ m / Real.sqrt W) * (u ^ m * Real.exp (-u)) := by
      rw [hscaled]
      ring
    _ ≤ (32 * C * (2 : ℝ) ^ m / Real.sqrt W) * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left (damped_power m hu) (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div]

/-- A single threshold in W handles all allowed moduli and all positive
horizontal distances s on the circle, however close s is to zero. -/
theorem disc_budget (B : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ W : ℝ in Filter.atTop, ∀ q : ℕ, ((q : ℕ) : ℝ) ≤ W ^ B →
      ∀ s R t : ℝ, R = (Real.sqrt W)⁻¹ → 0 < s → s ≤ R → 0 ≤ t →
        t ≤ 16 / 7 * (s / R) → t ≤ C * (s / R) ^ (2 * B + 1 + 1) →
        t * (R * ((2 / 5 : ℝ) * (1 + s) / s) +
          32 * (q : ℝ) * (R / s) * Real.exp (-(W / 2) * s)) < 1 := by
  let m := 2 * B + 1
  let K := 32 * C * (2 : ℝ) ^ m * (m.factorial : ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (32 : ℝ)),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (32 * K))]
    with W hW h32 hK q hq s R t hR hs hsr ht hlin hpow
  have hr : 0 < R := hs.trans_le hsr
  have hrsmall : R ≤ (1 : ℝ) / 32 := by
    rw [hR, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h32
  have hnear : t * (R * ((2 / 5 : ℝ) * (1 + s) / s)) ≤ 33 / 35 := by
    calc
      _ ≤ 16 / 7 * (s / R) * (R * ((2 / 5 : ℝ) * (1 + s) / s)) :=
        mul_le_mul_of_nonneg_right hlin (by positivity)
      _ = 32 / 35 * (1 + s) := by field_simp <;> ring
      _ ≤ _ := by linarith only [hsr, hrsmall]
  have hsmall : K / Real.sqrt W ≤ 1 / 32 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hW)]
    linarith only [hK]
  have hfar := (distant_bound B hC hW hq hR hs ht hpow).trans hsmall
  rw [mul_add]
  linarith only [hnear, hfar]

end RHRedPrimeRootDisc
