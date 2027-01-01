/- Adapted from Level.Descent.Density.Ends by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Cut
public import FrozenDescent.Density.Exponential

/-! Ends of the source interval. Binary count conditions only use bits within the octave. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide

def scale : ℕ := 1024 * 3 ^ 117000

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem count_mono (x : ℕ) : Monotone (oddCount x) :=
  monotone_nat_of_le_succ fun i => by rw [oddCount]; omega

theorem advance_lower (x t : ℕ) :
    3 ^ oddCount x t * x ≤ 2 ^ t * advance x t := (bounds x t).1

theorem advance_upper (x t : ℕ) :
    2 ^ t * (advance x t + 1) ≤ 3 ^ oddCount x t * (x + 2 ^ t) := (bounds x t).2

variable {t x n : ℕ}

theorem low_test (hx : x < 2 ^ (n + 1)) (hj : oddCount x t = 87000)
    (he : scale ≤ advance x t) : t + 47520 ≤ n := by
  have hh := advance_upper x t
  rw [hj] at hh
  have hb : 2 ^ t * (1024 * 3 ^ 30000) ≤ x + 2 ^ t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (3 : ℕ) ^ 87000 by positivity)
    apply le_trans _ hh
    have : 3 ^ 87000 * (2 ^ t * (1024 * 3 ^ 30000)) = 2 ^ t * scale := by
      unfold scale
      rw [show (117000 : ℕ) = 87000 + 30000 by decide, pow_add]
      rw [mul_left_comm, mul_left_comm (3 ^ 87000) 1024]
    rw [this]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm : 2 ^ (t + 47520) < 2 ^ (n + 1) := by
    rw [pow_add]
    have hn : 2 ^ 47520 + 1 ≤ 1024 * (3 : ℕ) ^ 30000 := by decide +kernel
    have hh' := Nat.mul_le_mul_left (2 ^ t) hn
    rw [mul_add, mul_one] at hh'
    exact lt_of_le_of_lt (Nat.le_of_add_le_add_right (hh'.trans hb)) hx
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm)

theorem high_test (hx : 2 ^ n ≤ x) (hj : oddCount x t ≤ 117000)
    (he : advance x t < scale) :
    n + 2 * oddCount x (min t n) ≤ min t n + 234012 := by
  rcases le_total n t with hle|hle
  · rw [min_eq_right hle]
    have := (count_mono x hle).trans hj
    omega
  rw [min_eq_left hle]
  have hm : 2 ^ n < 2 ^ t * (1024 * 4 ^ (117000 - oddCount x t)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := (3 : ℕ) ^ oddCount x t)
    refine lt_of_lt_of_le (lt_of_le_of_lt
      ((Nat.mul_le_mul_left _ hx).trans (advance_lower x t))
      (Nat.mul_lt_mul_of_pos_left he (by positivity))) ?_
    unfold scale
    have eq : 3 ^ 117000 = 3 ^ oddCount x t * (3 : ℕ) ^ (117000 - oddCount x t) :=
      by rw [← pow_add, Nat.add_sub_of_le hj]
    rw [eq, show 3 ^ oddCount x t * (2 ^ t * (1024 * 4 ^ (117000 - oddCount x t))) =
        2 ^ t * (1024 * (3 ^ oddCount x t * 4 ^ (117000 - oddCount x t))) by
      rw [mul_left_comm, mul_left_comm (3 ^ oddCount x t) 1024]]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by decide) _)))
  have h' : 2 ^ n < 2 ^ (t + (10 + 2 * (117000 - oddCount x t))) := by
    simpa only [pow_add, pow_mul, show (2 : ℕ) ^ 10 = 1024 by decide,
      show (2 : ℕ) ^ 2 = 4 by decide] using hm
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h'
  omega

end CollatzLocal.Descent
end
