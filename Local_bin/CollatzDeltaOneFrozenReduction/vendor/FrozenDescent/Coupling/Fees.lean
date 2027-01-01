/- Adapted from Level.Descent.Coupling.Fees by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Summing the costs of binary holds

A positive interval of length b contributes the valuation of b! and the
number of binary carries in one addition. The value at zero is separate.
-/

namespace Fuse.Linear

open Finset

private theorem prefix_val (k : ℕ) :
    (∑ i ∈ range k, padicValNat 2 (i + 1)) = padicValNat 2 k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k), Nat.add_comm]

/-- A complete descent through gaps k down to 1 costs at most 6k. -/
public theorem fee_sum (k : ℕ) : (∑ i ∈ range k, (fee (i + 1) + 1)) ≤ 6 * k := by
  simp only [fee, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id, prefix_val]
  have := padicValNat_factorial_le 2 k
  omega

private theorem positive_interval {x b K : ℕ} (hk : 0 < K) (ht : x + b < 2 ^ K) :
    (∑ i ∈ range b, padicValNat 2 (x + i + 1)) ≤ b + K := by
  have hlog : Nat.log 2 (x + b) < K := Nat.log_lt_of_lt_pow' hk.ne' ht
  have hbin : padicValNat 2 ((x + b).choose b) ≤ K := by
    rw [padicValNat_choose' (n := x) (k := b) hlog]
    exact (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)
  have hc : (x + b).choose b ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left _ _)
  have hp := prefix_val (x + b)
  rw [sum_range_add, prefix_val x, ← Nat.add_choose_mul_factorial_mul_factorial x b,
    padicValNat.mul (mul_ne_zero hc (Nat.factorial_ne_zero x)) (Nat.factorial_ne_zero b),
    padicValNat.mul hc (Nat.factorial_ne_zero x)] at hp
  have := padicValNat_factorial_le 2 b
  omega

private theorem interval_val {x b K : ℕ} (hk : 0 < K) (ht : x + b ≤ 2 ^ K) :
    (∑ i ∈ range b, padicValNat 2 (x + i)) ≤ b + K := by
  cases x with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      rw [sum_range_succ']
      simp only [zero_add, padicValNat_zero_right, add_zero, prefix_val]
      exact (padicValNat_factorial_le 2 b).trans (by omega)
  | succ x =>
    simp only [Nat.succ_add]
    exact positive_interval (x := x) (b := b) hk (by omega)

private theorem cap_bits {L a : ℕ} (h : Scale L a) : cap L + 2 ≤ 2 ^ (1024 * a) := by
  have hc : cap L ≤ 2 ^ (100 + 512 * a) := by
    rw [cap, pow_add]
    exact Nat.mul_le_mul_left _ h.upper
  have ha := h.one
  have ht : 2 ^ (100 + 512 * a + 2) ≤ 2 ^ (1024 * a) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < (2 : ℕ) ^ (100 + 512 * a) := by positivity
  rw [pow_add 2 _ 2] at ht
  omega

/-- The binary places above the interval length are charged only once. -/
public theorem fee_interval {L a : ℕ} (h : Scale L a) (x b : ℕ) (hb : x + b ≤ cap L + 2) :
    (∑ i ∈ range b, fee (x + i)) ≤ 6 * b + 1024 * a := by
  have hk : 0 < 1024 * a := Nat.mul_pos (by decide) h.one
  have hv := interval_val hk (hb.trans (cap_bits h))
  simp only [fee, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
  omega

end Fuse.Linear
