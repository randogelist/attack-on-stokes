/- Adapted from Level.Descent.Density.Time by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Roof

/-! The elapsed time between two cuts is bounded just by their heights. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {x i t p q H R : ℕ}

private theorem clock_log {j d : ℕ} (h : 2 ^ R * 2 ^ d ≤ 3 ^ j * 2 ^ H) :
    200 * (R + d) ≤ 317 * j + 200 * H := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 200, pow_add 2 (317 * j), pow_mul, pow_add, mul_comm 200 H, pow_mul]
  refine (Nat.pow_le_pow_left h 200).trans ?_
  rw [mul_pow, pow_right_comm 3, pow_mul 2 H]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide +kernel) _)

private theorem clock_cast {d : ℕ} (hx : x < 2 ^ H)
    (hz : 2 ^ R + 47 ≤ advance x d) (h : Low p q x d)
    (hs : 43 * p ≤ 27 * q) (hq : 0 < q) :
    200 * (R + d) ≤ 317 * oddCount x d + 200 * H := by
  have ha : (2 : ℝ) ^ R + 47 ≤ advance x d := by exact_mod_cast hz
  have hb : (x : ℝ) ≤ (2 : ℝ) ^ H := by exact_mod_cast hx.le
  have hc : (2 : ℝ) ^ R ≤ gain x d * 2 ^ H :=
    le_trans (by linarith only [ha, h.offset hs hq])
      (mul_le_mul_of_nonneg_left hb (gain_pos x d).le)
  rw [gain, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hc
  exact clock_log (by exact_mod_cast hc)

theorem Low.elapsed (h : Low p q x t) (hs : 43 * p ≤ 27 * q) (hq : 0 < q)
    (hi : i ≤ t) (hx : advance x i < 2 ^ H) (hz : 2 ^ R + 47 ≤ advance x t) :
    (200 * q - 317 * p) * (t - i) + 200 * q * R ≤ 200 * q * H := by
  have hu := clock_cast hx (d := t - i) (R := R)
    (by rw [← Slide.add, Nat.add_sub_of_le hi]; exact hz) (h.suffix hi) hs hq
  have hc := Nat.mul_le_mul_left q hu
  have hd := Nat.mul_le_mul_left 317 (h.left hi)
  rw [Nat.sub_mul]
  have hz' : 317 * p ≤ 200 * q := by omega
  have hb := Nat.mul_le_mul_right (t - i) hz'
  have eq := Nat.sub_add_cancel hb
  nlinarith only [hc, hd, eq]

end CollatzLocal.Descent
end
