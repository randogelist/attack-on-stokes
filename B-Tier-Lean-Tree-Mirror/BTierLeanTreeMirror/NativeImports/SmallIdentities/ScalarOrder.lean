import Mathlib.Data.Real.Basic

/-!
Small identity batch: direct ordered algebra in place of broad tactic imports.
Prepared source only; no native compilation or caller-replacement receipt.
-/
namespace BTierLeanTreeMirror.NativeImports.SmallIdentities.ScalarOrder

theorem dissipation_le {b paid initial radius : ℝ}
    (hp : 0 ≤ paid) (hlaw : b + paid ≤ initial) (hinit : initial ≤ radius) :
    b ≤ radius := by
  calc
    b = b + 0 := (add_zero b).symm
    _ ≤ b + paid := add_le_add_right hp b
    _ ≤ initial := hlaw
    _ ≤ radius := hinit

theorem dissipation_lt {b paid initial radius : ℝ}
    (hp : 0 < paid) (hlaw : b + paid ≤ initial) (hinit : initial ≤ radius) :
    b < radius := by
  calc
    b = b + 0 := (add_zero b).symm
    _ < b + paid := add_lt_add_right hp b
    _ ≤ initial := hlaw
    _ ≤ radius := hinit

theorem third_pos {ε : ℝ} (hε : 0 < ε) : 0 < ε / 3 :=
  div_pos hε (Nat.cast_pos.mpr (by decide : 0 < (3 : Nat)))

theorem two_thirds_lt {ε a b : ℝ} (hε : 0 < ε)
    (ha : a ≤ ε / 3) (hb : b ≤ ε / 3) : a + b < ε := by
  have hthree : (0 : ℝ) < 3 := Nat.cast_pos.mpr (by decide : 0 < (3 : Nat))
  have htwo : (2 : ℝ) < 3 := Nat.cast_lt.mpr (by decide : (2 : Nat) < 3)
  calc
    a + b ≤ ε / 3 + ε / 3 := add_le_add ha hb
    _ = (2 * ε) / 3 := by rw [← add_div, two_mul]
    _ < ε := (div_lt_iff₀ hthree).2 (by
      calc
        2 * ε < 3 * ε := mul_lt_mul_of_pos_right htwo hε
        _ = ε * 3 := mul_comm _ _)

theorem double_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ 2 * q :=
  mul_nonneg (Nat.cast_nonneg 2) hq

theorem gauge_nonneg {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) :
    0 ≤ 4 * β * q :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg 4) hβ) hq

theorem quadratic_reassoc (q β x : ℝ) :
    q + β * x * x = q + β * (x * x) := by rw [mul_assoc]

theorem quadratic_square (q β x : ℝ) :
    q + β * (x * x) = q + β * x ^ 2 := by rw [pow_two]

theorem collect_lipschitz (β d x z : ℝ) :
    β * d * x + β * z * d = β * (x + z) * d := by
  rw [mul_add, add_mul]
  ac_rfl

theorem double_radius_sum (q : ℝ) : 2 * q + 2 * q = 4 * q := by
  have h : (2 : ℝ) * 2 = 4 := (Nat.cast_mul (α := ℝ) 2 2).symm
  rw [← two_mul, ← mul_assoc (2 : ℝ) 2, h]

/-- Specialize c to Q z x for the quadratic fixed-point difference. -/
theorem translated_difference {A : Type u} [AddCommGroup A] (b x z c : A) :
    (b + x) - (b + z) = (x - c) + (c - z) := by
  calc
    (b + x) - (b + z) = x - z := by
      apply sub_eq_iff_eq_add.mpr
      calc
        b + x = b + ((x - z) + z) :=
          congrArg (fun t => b + t) (sub_add_cancel x z).symm
        _ = (x - z) + (b + z) := by ac_rfl
    _ = (x - c) + (c - z) := by
      apply sub_eq_iff_eq_add.mpr
      calc
        x = (x - c) + c := (sub_add_cancel x c).symm
        _ = (x - c) + ((c - z) + z) :=
          congrArg (fun t => (x - c) + t) (sub_add_cancel c z).symm
        _ = ((x - c) + (c - z)) + z := (add_assoc _ _ _).symm

end BTierLeanTreeMirror.NativeImports.SmallIdentities.ScalarOrder
