import Mathlib

/-! Small exact comparisons for the residue and binomial estimates.
The long blocks are assembled using monotonicity on the nonnegative axis. -/
namespace CollatzUniformPrefixBound.TiltBounds
set_option autoImplicit false
set_option maxHeartbeats 600000

private theorem residue_blocks {x y w t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (h₁ : x^7 ≤ y^7 * w^4) (h₂ : x^2 ≤ t * y^2 * w^4) :
    x^128 ≤ t * y^128 * w^76 := by
  calc
    x^128 = (x^7)^18 * x^2 := by rw [← pow_mul, ← pow_add]
    _ ≤ (y^7 * w^4)^18 * (t * y^2 * w^4) :=
      mul_le_mul (pow_le_pow_left₀ (pow_nonneg hx _) h₁ 18) h₂
        (sq_nonneg _) (by positivity)
    _ = t * y^128 * w^76 := by
      have ey : y^128 = (y^7)^18 * y^2 := by rw [← pow_mul, ← pow_add]
      have ew : w^76 = (w^4)^18 * w^4 := by rw [← pow_mul, ← pow_add]
      rw [mul_pow, ey, ew]
      ac_rfl

theorem residue : (1 + 3/2 : ℝ)^128 ≤ (3/4 : ℝ) * 2^128 * (3/2 : ℝ)^76 :=
  residue_blocks (x := 1+3/2) (y := 2) (w := 3/2) (t := 3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem modulus_blocks {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x^5 ≤ y^8) (h₂ : x^4 ≤ y^7) : x^76 ≤ y^124 := by
  have h : x^19 ≤ y^31 := by
    calc
      x^19 = (x^5)^3 * x^4 := by rw [← pow_mul, ← pow_add]
      _ ≤ (y^8)^3 * y^7 :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg hx _) h₁ 3) h₂
          (pow_nonneg hx _) (pow_nonneg (pow_nonneg hy _) _)
      _ = y^31 := by rw [← pow_mul, ← pow_add]
  calc
    x^76 = (x^19)^4 := pow_mul x 19 4
    _ ≤ (y^31)^4 := pow_le_pow_left₀ (pow_nonneg hx _) h 4
    _ = y^124 := (pow_mul y 31 4).symm

theorem modulus : (3 : ℝ)^76 ≤ 2^124 :=
  modulus_blocks (x := 3) (y := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A shared sixth-power comparison works in both tails. -/
private theorem six_blocks {x w : ℝ} (hx : 0 ≤ x)
    (h : x^6 ≤ (101/100 : ℝ) * w^3) :
    x^36 ≤ (101/100 : ℝ)^6 * w^18 := by
  calc
    x^36 = (x^6)^6 := pow_mul x 6 6
    _ ≤ ((101/100 : ℝ) * w^3)^6 := pow_le_pow_left₀ (pow_nonneg hx _) h 6
    _ = _ := by rw [mul_pow, ← pow_mul]

private theorem damping : (199/200 : ℝ)^4 ≤ (999/1000 : ℝ)^20 := by
  calc
    _ ≤ ((999/1000 : ℝ)^5)^4 := pow_le_pow_left₀ (by norm_num) (by norm_num) 4
    _ = _ := (pow_mul _ 5 4).symm

theorem lower_rate :
    (19/20 : ℝ)^36 ≤ (999/1000 : ℝ)^20 * (9/10 : ℝ)^17 := by
  have h : (101/100 : ℝ)^6 * (9/10) ≤ (199/200 : ℝ)^4 := by norm_num
  calc
    _ ≤ (101/100 : ℝ)^6 * (9/10 : ℝ)^18 :=
      six_blocks (x := 19/20) (w := 9/10) (by norm_num) (by norm_num)
    _ = ((101/100 : ℝ)^6 * (9/10)) * (9/10 : ℝ)^17 := by
      rw [mul_assoc, ← pow_succ']
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans damping) (by positivity)

theorem upper_rate :
    (21/20 : ℝ)^36 ≤ (999/1000 : ℝ)^20 * (11/10 : ℝ)^19 := by
  have h : (101/100 : ℝ)^6 ≤ (199/200 : ℝ)^4 * (11/10) := by norm_num
  calc
    _ ≤ (101/100 : ℝ)^6 * (11/10 : ℝ)^18 :=
      six_blocks (x := 21/20) (w := 11/10) (by norm_num) (by norm_num)
    _ ≤ ((999/1000 : ℝ)^20 * (11/10)) * (11/10 : ℝ)^18 :=
      mul_le_mul_of_nonneg_right
        (h.trans (mul_le_mul_of_nonneg_right damping (by norm_num))) (by positivity)
    _ = _ := by rw [mul_assoc, ← pow_succ']

theorem lower_length : (1 : ℝ) ≤ 10 * (19/20 : ℝ)^40 := by
  have h : (8/25 : ℝ) ≤ (19/20 : ℝ)^20 := by
    calc
      _ ≤ (4/5 : ℝ)^5 := by norm_num
      _ ≤ ((19/20 : ℝ)^4)^5 := pow_le_pow_left₀ (by norm_num) (by norm_num) 5
      _ = _ := (pow_mul _ 4 5).symm
  calc
    _ ≤ 10 * (8/25 : ℝ)^2 := by norm_num
    _ ≤ 10 * ((19/20 : ℝ)^20)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num)
    _ = _ := by rw [← pow_mul]

theorem upper_length : (21/20 : ℝ)^20 ≤ 10 := by
  calc
    _ = ((21/20 : ℝ)^4)^5 := pow_mul _ 4 5
    _ ≤ (5/4 : ℝ)^5 := pow_le_pow_left₀ (by positivity) (by norm_num) 5
    _ ≤ _ := by norm_num

end CollatzUniformPrefixBound.TiltBounds
