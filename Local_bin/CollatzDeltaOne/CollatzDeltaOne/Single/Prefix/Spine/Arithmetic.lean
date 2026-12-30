import Mathlib

/-! Scalar arithmetic for the cutoff proof. One unit is δ/128.
All variables below are scalars. No tree, finset or iterate is unfolded. -/
namespace CollatzDeltaOne.Single.Prefix.Arithmetic
set_option autoImplicit false

theorem retained {A δ m e x z : ℝ} (ha : δ/8 ≤ A)
    (hm : A - δ/256 < m) (he : e < δ/256) (hf : x + m - e ≤ z) :
    x + 15*(δ/128) ≤ z := by
  linarith only [ha,hm,he,hf]

theorem target (δ x : ℝ) : δ*x/64 = 2*(δ/128)*x := by
  rw [← div_mul_eq_mul_div, show δ/64 = 2*(δ/128) by ring]

theorem charge {u c x b : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hx : x ≤ 3*b) (hc : c < 2*u*x) : c/b < 6*u := by
  apply (div_lt_iff₀ hb).mpr
  calc
    c < 2*u*x := hc
    _ ≤ 2*u*(3*b) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 6*u*b := by ring

theorem advance {x y z f u : ℝ} (hg : x+15*u ≤ z)
    (hs : z ≤ y+f) (hf : f < 6*u) : x+9*u ≤ y := by
  linarith only [hg,hs,hf]

theorem ceiling {δ C k : ℝ} (hc : C ≤ 32*(δ/128)*k) :
    C + 4*δ*k ≤ 544*(δ/128)*k := by
  calc
    _ ≤ 32*(δ/128)*k + 4*δ*k := add_le_add hc le_rfl
    _ = _ := by
      rw [← add_mul, show 32*(δ/128)+4*δ = 544*(δ/128) by ring]

theorem gap {u k : ℝ} (hu : 0 < u) (hk : 0 < k) :
    544*u*k < 63*k*(9*u) := by
  calc
    _ = 544*(u*k) := mul_assoc _ _ _
    _ < 567*(u*k) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos hu hk)
    _ = _ := by rw [show (567:ℝ) = 63*9 by norm_num]; ac_rfl

theorem time {t k : ℕ} (ht : t < k+63*k) : 2*t+2 ≤ 128*k := by omega

theorem cut {X B k : ℕ} (hx : 2*B+2 ≤ X) (hpow : X < 2^(k+1)) :
    0 < X/2 ∧ B ≤ X/2 ∧ 2*(X/2) ≤ X ∧ X ≤ 3*(X/2) ∧ X/2 ≤ 2^k := by
  rw [pow_succ] at hpow
  omega

end CollatzDeltaOne.Single.Prefix.Arithmetic
