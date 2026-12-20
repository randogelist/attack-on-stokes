import Mathlib

/-! A uniform bound for the weight that can come from prime predecessors. -/

namespace RHRedPrimeRoot
open Filter

/-- Every reduced residue modulo an even number is odd. Halving and
rounding down is therefore injective on the reduced residues. -/
private theorem totient_even_bound {q : ℕ} (he : 2 ∣ q) :
    (q.totient : ℝ) ≤ (q : ℝ) / 2 := by
  have hc : q.totient ≤ q / 2 := by
    rw [Nat.totient_eq_card_coprime, ← Finset.card_range (q / 2)]
    refine Finset.card_le_card_of_injOn (fun i : ℕ => i / 2) ?_ ?_
    · intro i hi
      change i ∈ (Finset.range q).filter (fun a => q.Coprime a) at hi
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      change i / 2 ∈ Finset.range (q / 2)
      exact Finset.mem_range.mpr (by omega)
    · intro i hi j hj hij
      change i ∈ (Finset.range q).filter (fun a => q.Coprime a) at hi
      change j ∈ (Finset.range q).filter (fun a => q.Coprime a) at hj
      have hi' : ¬ 2 ∣ i := fun h =>
        Nat.not_coprime_of_dvd_of_dvd one_lt_two he h (Finset.mem_filter.mp hi).2
      have hj' : ¬ 2 ∣ j := fun h =>
        Nat.not_coprime_of_dvd_of_dvd one_lt_two he h (Finset.mem_filter.mp hj).2
      change i / 2 = j / 2 at hij
      omega
  have h : q.totient * 2 ≤ q := by omega
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast h

private theorem log_power_small (m : ℕ) :
    ∀ᶠ y : ℝ in atTop, Real.log y ^ m ≤ y := by
  have ht := (isLittleO_log_rpow_rpow_atTop (m : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [ht, eventually_ge_atTop (1 : ℝ)] with y h hy
  simpa only [Real.rpow_natCast, Real.rpow_one, one_mul,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hy) m),
    Real.norm_of_nonneg (zero_le_one.trans hy)] using h

open Finset

/-- Split the primes at an arbitrary threshold z. Those above z each
contribute at least log z to θ, and there are at most z below it. -/
private theorem counting_split {u z : ℝ} (hu : 0 ≤ u) (hz : 1 ≤ z) :
    (Nat.primeCounting ⌊u⌋₊ : ℝ) * Real.log z ≤ Real.log 4 * u + z * Real.log z := by
  let S := Nat.primesLE ⌊u⌋₊
  have hc : ((S.filter (fun p : ℕ => (p : ℝ) ≤ z)).card : ℝ) ≤ z := by
    refine le_trans ?_ (Nat.floor_le (zero_le_one.trans hz))
    apply Nat.cast_le.mpr
    rw [show ⌊z⌋₊ = (Icc 1 ⌊z⌋₊).card by simp]
    refine card_le_card fun p hp => ?_
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, Nat.le_floor h⟩
  calc
    _ = ∑ _p ∈ S, Real.log z := by simp [S]
    _ ≤ ∑ p ∈ S, (Real.log p + if (p : ℝ) ≤ z then Real.log z else 0) := by
      refine sum_le_sum fun p _ => ?_
      split_ifs with h
      · exact le_add_of_nonneg_left (Real.log_natCast_nonneg p)
      · rw [add_zero]
        exact Real.log_le_log (zero_lt_one.trans_le hz) (le_of_not_ge h)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      have h := Chebyshev.theta_le_log4_mul_x hu
      rw [Chebyshev.theta_eq_sum_primesLE] at h
      exact add_le_add h (mul_le_mul_of_nonneg_right hc (Real.log_nonneg hz))

/-- The split at y^(15/16) works for the entire range of moduli.
The small-prime error absorbs q at once, without an integral estimate for π. -/
theorem predecessor_budget (A : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 1 < q → 2 ∣ q → (q : ℝ) ≤ Real.log y ^ A →
      (q : ℝ) ^ 2 ≤ y ∧
      (q.totient : ℝ) * ((Nat.primeCounting ⌊y / q⌋₊ : ℝ) * Real.log y) ≤
        (4 : ℝ) / 5 * y := by
  have ht := (isLittleO_log_rpow_rpow_atTop ((A + 1 : ℕ) : ℝ)
    (show (0 : ℝ) < 1 / 16 by norm_num)).bound (show (0 : ℝ) < 1 / 10 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), log_power_small (A * 2), ht]
    with y hy hsmall hs q hq he hA
  have hy0 := zero_lt_one.trans hy
  have hl := Real.log_pos hy
  have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hq)
  rw [pow_mul] at hsmall
  refine ⟨(pow_le_pow_left₀ hq0.le hA 2).trans hsmall, ?_⟩
  let z := y ^ (15 / 16 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hy.le (by norm_num)
  have hz0 := zero_le_one.trans hz
  have hp : Real.log y ^ (A + 1) ≤ 1 / 10 * y ^ (1 / 16 : ℝ) := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl.le (A + 1)),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le (1 / 16 : ℝ))] using hs
  have hzlog : Real.log z ≤ Real.log y :=
    Real.log_le_log (zero_lt_one.trans_le hz) (Real.rpow_le_self_of_one_le hy.le (by norm_num))
  have he' : z * Real.log z ≤ 1 / 10 * (y / q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq0, mul_assoc]
    calc
      _ ≤ z * (Real.log y ^ A * Real.log y) :=
        mul_le_mul_of_nonneg_left
          ((mul_le_mul hzlog hA hq0.le hl.le).trans_eq (mul_comm _ _)) hz0
      _ ≤ z * (1 / 10 * y ^ (1 / 16 : ℝ)) := by
        rw [← pow_succ]
        exact mul_le_mul_of_nonneg_left hp hz0
      _ = _ := by
        unfold z
        rw [mul_left_comm, ← Real.rpow_add hy0, show (15 / 16 + 1 / 16 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have hu := div_nonneg hy0.le hq0.le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  have hcount := (counting_split hu hz).trans (add_le_add (mul_le_mul_of_nonneg_right hlog4 hu) he')
  unfold z at hcount
  rw [Real.log_rpow hy0] at hcount
  let P : ℝ := Nat.primeCounting ⌊y / q⌋₊
  have hweight : P * Real.log y ≤ (8 / 5 : ℝ) * (y / q) := by
    unfold P
    linarith only [hcount]
  calc
    _ ≤ ((q : ℝ) / 2) * (8 / 5 * (y / q)) :=
      mul_le_mul (totient_even_bound he) hweight
        (mul_nonneg (Nat.cast_nonneg _) hl.le) (by positivity)
    _ = _ := by field_simp; ring

end RHRedPrimeRoot
