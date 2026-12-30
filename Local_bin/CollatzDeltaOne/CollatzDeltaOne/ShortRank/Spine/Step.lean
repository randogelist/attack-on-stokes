import CollatzDeltaOne.Spine.Inverse

/-! One inverse window with the odd departure at position 2*x. -/
namespace CollatzDeltaOne.ShortRank
open CollatzAP
set_option autoImplicit false

private theorem cancel_doubles (k u : ℕ) : orbit k (2 ^ k * u) = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ_first, pow_succ', mul_assoc, h_double]
    exact ih

private theorem two_pow_twice (k : ℕ) : (2 : ℕ) ^ (2 * k) = 4 ^ k := by
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]

theorem step {x l y : ℕ} (hx : x < l) (hy : y % 3 = 1) :
    ∃ z : ℕ, orbit (2 * l) z = y ∧ 3 * z + 4 ^ x = 4 ^ l * y := by
  let r := l - x
  have hl : x + r = l := by dsimp [r]; omega
  have hr : 2 * r = 2 * r - 1 + 1 := by omega
  let v := pivot r (y / 3)
  have hv : 3 * v + 1 = 4 ^ r * y := by
    change 3 * pivot r (y / 3) + 1 = _
    rw [pivot_center, show 3 * (y / 3) + 1 = y by omega]
  have he : 3 * v + 1 = 2 * (2 ^ (2 * r - 1) * y) := by
    calc
      _ = 4 ^ r * y := hv
      _ = 2 ^ (2 * r) * y := by rw [two_pow_twice]
      _ = 2 ^ (2 * r - 1 + 1) * y := by rw [← hr]
      _ = _ := by rw [pow_succ', mul_assoc]
  have hh : H v = 2 ^ (2 * r - 1) * y := by
    unfold H
    split <;> omega
  refine ⟨2 ^ (2 * x) * v, ?_, ?_⟩
  · rw [show 2 * l = 2 * r + 2 * x by omega, orbit_add, cancel_doubles,
      hr, orbit_succ_first, hh, cancel_doubles]
  · calc
      _ = 4 ^ x * (3 * v + 1) := by rw [two_pow_twice]; ring
      _ = 4 ^ x * (4 ^ r * y) := by rw [hv]
      _ = 4 ^ l * y := by rw [← mul_assoc, ← pow_add, hl]

end CollatzDeltaOne.ShortRank
