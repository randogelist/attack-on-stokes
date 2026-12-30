import CollatzDeltaOne.Spine.OneCell.PrefixTest
import CollatzDeltaOne.Spine.OneCell.Harmonic
import CollatzDeltaOne.Spine.OneCell.Reserve

/-! Cancel the factor two and clear all denominators once, before
specializing the powers. The resulting comparison uses natural numbers. -/
namespace CollatzDeltaOne.OneCell
set_option autoImplicit false

def crossCheck (a b m X c : ℕ) : Bool :=
  let uv := upperPair m m
  decide (a * (uv.2 * X) < (uv.1 * c) * b)

private theorem cancel_two (x y : ℚ) : 2*x < 2*y ↔ x < y := by
  constructor <;> intro h <;> linarith only [h]

private theorem clear_ratios (a b u v X c : ℕ)
    (hb : 0 < b) (hv : 0 < v) (hx : 0 < X) :
    2 * ((a:ℚ) / b) < 2 * ((u:ℚ) / v) * ((c:ℚ) / X) ↔
      a * (v * X) < (u * c) * b := by
  have hb' : (0:ℚ) < b := Nat.cast_pos.mpr hb
  have hv' : (0:ℚ) < v := Nat.cast_pos.mpr hv
  have hx' : (0:ℚ) < X := Nat.cast_pos.mpr hx
  rw [mul_assoc (2:ℚ) ((u:ℚ) / v) ((c:ℚ) / X), cancel_two, div_mul_div_comm,
      div_lt_div_iff₀ hb' (mul_pos hv' hx')]
  constructor <;> intro h <;> exact_mod_cast h

private theorem check_generic (p : ℚ) (a b m X T : ℕ)
    (hp : p = 2 * ((a:ℚ) / b)) (hb : 0 < b) (hm : 0 < m) (hx : 0 < X) :
    prefixCheck p m X T = true ↔
      a * (upperDen m * X) < (upperNum m * (witnessed X T).card) * b := by
  rw [prefixCheck, decide_eq_true_eq, hp, upper_eq hm]
  exact clear_ratios a b _ _ X _ hb (upperDen_pos hm) hx

theorem check_nat_iff {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (T : ℕ) :
    prefixCheck (rationalReserve Q L) m X T = true ↔
      cutNum * (upperDen m * X) < (upperNum m * (witnessed X T).card) * cutDen :=
  check_generic _ _ _ m X T reserve_reduced cutDen_pos hm hx

private theorem cross_spec (a b m X c : ℕ) :
    crossCheck a b m X c = true ↔ a * (upperDen m * X) < (upperNum m * c) * b := by
  simp only [crossCheck,upperDen,upperNum,decide_eq_true_eq]

theorem check_cross_iff {m X : ℕ} (hm : 0 < m) (hx : 0 < X) (T : ℕ) :
    prefixCheck (rationalReserve Q L) m X T = true ↔
      crossCheck cutNum cutDen m X (witnessed X T).card = true :=
  (check_nat_iff hm hx T).trans
    (cross_spec cutNum cutDen m X (witnessed X T).card).symm

end CollatzDeltaOne.OneCell
