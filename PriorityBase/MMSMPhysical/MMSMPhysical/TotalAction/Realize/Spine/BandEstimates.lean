import MMSMPhysical.TotalAction.Spine.Damping

/-!
BX31. Convert the separate ball and shell Bernstein estimates into the
common amplitude (64). The frequency is held fixed during each time test.
-/
noncomputable section
open Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MMSMPhysical.TotalAction.Realize

open Dyadic

def scale (d : ℕ) (ν : ℝ) : ℝ := (((d : ℝ) + 1) * Real.log 2) / (6 * ν)

def epsilon (d : ℕ) : ℝ :=
  1 / (16 * (2 : ℝ) ^ d * (2 : ℝ) ^ ((d : ℝ) / 2))

def frequency (k : ℝ) (i : ℕ) : ℝ := (2 : ℝ) ^ i * k

/-- The L∞ estimate from the initial ball and the first j+1 annuli.
The L² mass in each annulus is bounded by the mass above its lower edge. -/
def envelope (d : ℕ) (k E : ℝ) (Y : ℕ → ℝ) (j : ℕ) : ℝ :=
  Real.sqrt (k ^ d * E) +
    ∑ i ∈ Finset.range (j + 1), Real.sqrt (frequency k (i + 1) ^ d * Y i)

variable {d j : ℕ} {ν t k E : ℝ}

lemma frequency_pos (hk : 0 < k) (i : ℕ) : 0 < frequency k i := by
  unfold frequency
  positivity

lemma frequency_power (k : ℝ) (i m : ℕ) :
    frequency k i ^ m = ((2 : ℝ) ^ m) ^ i * k ^ m := by
  unfold frequency
  rw [mul_pow, ← pow_mul, Nat.mul_comm i m, pow_mul]

/-- At the chosen scale the physical cooling rate is exactly (63). -/
theorem damping_eq (hd : 1 ≤ d) (hv : 0 < ν)
    (hscale : k ^ 2 * t = scale d ν) (j : ℕ) :
    damping d j = 2 * ν * t * frequency k (j+1) ^ 2 := by
  have hc : ((↑(d - 1 + 2 : ℕ) : ℝ) * Real.log 2) = 6 * ν * (k ^ 2 * t) := by
    have h : d - 1 + 2 = d + 1 := by omega
    rw [h, Nat.cast_add, Nat.cast_one, hscale, scale]
    field_simp <;> ring
  have hcancel : ((2 : ℝ) ^ 2) ^ j * (1 / 4 : ℝ) ^ j = 1 := by
    rw [← mul_pow]
    norm_num
  rw [damping, delay_increment, div_eq_iff (by positivity), hc, frequency_power,
    pow_succ ((2 : ℝ) ^ 2) j]
  calc
    _ = 6 * ν * (k ^ 2 * t) * (((2 : ℝ) ^ 2) ^ j * (1 / 4 : ℝ) ^ j) := by
      rw [hcancel, mul_one]
    _ = _ := by ring

lemma root_power {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    Real.sqrt (x ^ m) = x ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx,
    show (m : ℝ) * (1 / 2) = (m : ℝ) / 2 by ring]

lemma band_product (hd : 1 ≤ d) (k E : ℝ) (i : ℕ) :
    frequency k (i + 1) ^ d * budget d E i = (2 : ℝ) ^ d * (k ^ d * E) := by
  rw [frequency_power, pow_succ, budget, ratio_dyadic d hd, inv_pow]
  field_simp <;> ring

lemma envelope_le (hd : 1 ≤ d) (hk : 0 < k) {Y : ℕ → ℝ}
    (hist : ∀ i ≤ j, Y i ≤ budget d E i) :
    envelope d k E Y j ≤
      k ^ ((d : ℝ) / 2) * Real.sqrt E *
        (1 + ((j+1 : ℕ) : ℝ) * (2 : ℝ) ^ ((d : ℝ) / 2)) := by
  have hs : (∑ i ∈ Finset.range (j+1),
      Real.sqrt (frequency k (i+1) ^ d * Y i)) ≤
      ∑ _i ∈ Finset.range (j+1), Real.sqrt ((2 : ℝ) ^ d * (k ^ d * E)) := by
    refine Finset.sum_le_sum fun i hi => Real.sqrt_le_sqrt ?_
    rw [← band_product hd k E i]
    exact mul_le_mul_of_nonneg_left (hist i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (pow_nonneg (frequency_pos hk _).le _)
  unfold envelope
  refine (add_le_add le_rfl hs).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d),
    Real.sqrt_mul (pow_nonneg hk.le d), root_power hk.le,
    root_power (by norm_num : (0 : ℝ) ≤ 2)]
  ring

lemma linear_count (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ j by positivity]

lemma shell_count (j : ℕ) {S : ℝ} (hs : 0 ≤ S) :
    1 + ((j+1 : ℕ) : ℝ) * S ≤ (1 + S) * (2 : ℝ) ^ (j+1) := by
  have h := linear_count (j+1)
  have hc : ((j+1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j+1) := by linarith
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (j+1) := by
    linarith [show (0 : ℝ) ≤ ((j+1 : ℕ) : ℝ) by positivity]
  linarith only [mul_le_mul_of_nonneg_right hc hs, hp]

/-- Bound the low-frequency amplitude directly by one third of the forcing
allowance. This uses all older bands at a single time, with no bound on
the new high energy as an induction hypothesis. -/
theorem envelope_share (hd : 1 ≤ d) (hv : 0 < ν) (hk : 0 < k)
    (hsmall : k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E ≤ epsilon d * ν)
    {Y : ℕ → ℝ} (hist : ∀ i ≤ j, Y i ≤ budget d E i) :
    envelope d k E Y j ≤ (ratio d / 2 / 3) * ν * frequency k (j+1) := by
  let S := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hs : 1 ≤ S := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (by positivity : 0 ≤ (d : ℝ) / 2)
  have hshare : (1 + S) * epsilon d ≤ ratio d / 2 / 3 := by
    have a := forcing_share d hd hs
    unfold epsilon
    change (1 + S) * (1 / (16 * (2 : ℝ) ^ d * S)) ≤ _
    rw [← mul_div_assoc, mul_one]
    exact a
  have hsplit : k ^ ((d : ℝ) / 2) = k ^ (((d : ℝ) - 2) / 2) * k := by
    rw [show (d : ℝ) / 2 = ((d : ℝ) - 2) / 2 + 1 by ring,
      Real.rpow_add hk, Real.rpow_one]
  refine (envelope_le hd hk hist).trans ?_
  calc
    _ ≤ k ^ ((d : ℝ) / 2) * Real.sqrt E * ((1 + S) * (2 : ℝ) ^ (j+1)) :=
      mul_le_mul_of_nonneg_left (shell_count j (zero_le_one.trans hs)) (by positivity)
    _ = (k ^ (((d : ℝ) - 2) / 2) * Real.sqrt E) * ((1+S) * frequency k (j+1)) := by
      rw [hsplit, frequency]
      ring
    _ ≤ (epsilon d * ν) * ((1+S) * frequency k (j+1)) :=
      mul_le_mul_of_nonneg_right hsmall
        (mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans hs)) (frequency_pos hk _).le)
    _ = ((1+S) * epsilon d) * ν * frequency k (j+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hshare hv.le)
      (frequency_pos hk _).le

end MMSMPhysical.TotalAction.Realize
end
