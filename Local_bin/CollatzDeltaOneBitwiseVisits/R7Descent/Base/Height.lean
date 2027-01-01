-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Base.Seed
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Height of a selected inverse path

Each inverse letter consumes a factor of three from the preceding
doublings. Bounding the logarithms in both directions identifies the
exact ceiling of the logarithmic height cost for the fixed trace.
-/

@[expose] public section
namespace CollatzLocal.Gate
open CollatzLocal.Five FourRoute

theorem trace_three {u t r E : ℕ} (h : Trace u t r E) : 3 ^ r * t ≤ 2 ^ E * u := by
  induction h with
  | refl => simp
  | @doubles v r E p d ih =>
    rw [Nat.add_comm E d, pow_add, Nat.mul_assoc, Nat.mul_left_comm (3 ^ r)]
    exact Nat.mul_le_mul_left _ ih
  | @letter v r E d t p hd ht he ih =>
    calc
      _ = 3 ^ r * (3 * t) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 3 ^ r * (3 * t + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = 2 ^ d * (3 ^ r * v) := by rw [he, Nat.mul_left_comm]
      _ ≤ 2 ^ d * (2 ^ E * u) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [Nat.add_comm E d, pow_add, Nat.mul_assoc]

theorem log_cut :
    9179584 * Real.log 2 < 5791673 * Real.log 3 ∧
    5791673 * Real.log 3 < 9179585 * Real.log 2 := by
  constructor
  · linarith only [Real.log_two_lt_d9, Real.log_three_gt_d9]
  · linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]

private theorem pow_of_log {x y m n : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : (m : ℝ) * Real.log x ≤ (n : ℝ) * Real.log y) :
    x ^ m ≤ y ^ n := by
  have hp : (x : ℝ) ^ m ≤ (y : ℝ) ^ n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_pow, Real.log_pow]
  exact_mod_cast hp

theorem trace_height_of {u t r E A m : ℕ} (h : Trace u t r E)
    (he : m + A = E) (hm : (m : ℝ) * Real.log 2 ≤ (r : ℝ) * Real.log 3) :
    t ≤ 2 ^ A * u := by
  have hp : (2 : ℕ) ^ m ≤ 3 ^ r :=
    pow_of_log (by decide) (by decide) (by push_cast; exact hm)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  calc
    _ ≤ 3 ^ r * t := Nat.mul_le_mul_right _ hp
    _ ≤ 2 ^ E * u := trace_three h
    _ = _ := by rw [← he, pow_add, Nat.mul_assoc]

theorem trace_height {u t : ℕ} (h : Trace u t 5791673 3752023969) :
    t ≤ 2 ^ (3742844385 : ℕ) * u :=
  trace_height_of (m := 9179584) h (by decide) (by push_cast; exact log_cut.1.le)

private theorem height_trans {t u B A j M : ℕ} (ht : t ≤ 2 ^ A * u)
    (hu : u ≤ 2 ^ j * B) (hs : A + j = M) : t ≤ 2 ^ M * B := by
  rw [← hs, pow_add, Nat.mul_assoc]
  exact ht.trans (Nat.mul_le_mul_left _ hu)

theorem low_cost_seed {b B : ℕ} (hb : Odd b) (hu : ¬ 3 ∣ b) (hbB : b ≤ B) :
    ∃ t k : ℕ, Odd t ∧ 1024 ≤ t ∧ 4 * B ≤ t ∧ t ≤ 2 ^ (3748636068 : ℕ) * B ∧
      3740000000 ≤ Real.logb 2 ((t : ℝ) / B) ∧
      0.14 ≤ massAt t 96 ∧ massAt t 95 ≤ 2 * massAt t 96 ∧
      collatzAccel^[5791674] t = b ∧ (∀ i < 5791674, B < collatzAccel^[i] t) ∧
      collatz^[k] t = b ∧ (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / b) + 3 * (5791674 : ℝ) := by
  obtain ⟨u, e, ho, hz, hl, hh, hbu⟩ := lift_unit hb hu hbB 5791673
  obtain ⟨t, h, ht, hm, _⟩ := chosen_start (q := 99652) rfl ho.pos hz
  obtain ⟨hmass, hratio⟩ := entry_handoff (massAt_nonneg t 0) hm (early_comparison ht.pos)
  obtain ⟨hmin, hfour, _, htall, hacc, hguard, k, hord, hcost⟩ :=
    assemble hb hbB ho ht (by decide) (by decide) hl hh hbu h
  have hmax : t ≤ 2 ^ (3748636068 : ℕ) * B := height_trans (trace_height h) hh (by decide)
  refine ⟨t, k, ht, hmin, hfour, hmax, le_trans ?_ htall, hmass, hratio,
    hacc, hguard, hord, ?_⟩
  · norm_num
  · simpa only [show (5791673 + 1 : ℕ) = 5791674 by decide, Nat.cast_ofNat] using hcost

end CollatzLocal.Gate
end
