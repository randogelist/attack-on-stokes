import Mathlib

set_option autoImplicit false

noncomputable section

namespace AnnihilatorPNT

/-- The continuous periodic extension of the second Bernoulli polynomial. -/
def bernoulli (x : ℝ) : ℝ :=
  Int.fract x ^ 2 - Int.fract x + 1 / 6

@[simp] theorem bernoulli_zero : bernoulli 0 = 1 / 6 := by
  norm_num [bernoulli, Int.fract_zero]

theorem bernoulli_bound (x : ℝ) : |bernoulli x| ≤ 1 := by
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  unfold bernoulli
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hx'.le)]

private theorem bernoulli_lipschitz_of_le {x y : ℝ} (hxy : x ≤ y) :
    |bernoulli x - bernoulli y| ≤ |x - y| := by
  have hx := Int.fract_nonneg x
  have hx' := Int.fract_lt_one x
  have hy := Int.fract_nonneg y
  have hy' := Int.fract_lt_one y
  have hxsum := Int.fract_add_floor x
  have hysum := Int.fract_add_floor y
  have factor : bernoulli x - bernoulli y =
      (Int.fract x - Int.fract y) * (Int.fract x + Int.fract y - 1) := by
    unfold bernoulli
    ring
  rw [factor, abs_mul]
  rcases (Int.floor_mono hxy).eq_or_lt with heq | hlt
  · -- On one unit interval, the difference of the phases is unchanged.
    rw [heq] at hxsum
    have hd : Int.fract x - Int.fract y = x - y := by linarith
    have hs : |Int.fract x + Int.fract y - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [hd]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (abs_nonneg (x - y))
  · -- Across an integer, the distance to the two endpoints bounds the second factor.
    have hstep : ⌊x⌋ + 1 ≤ ⌊y⌋ := by omega
    have hgap : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hstep
    have hd : |Int.fract x - Int.fract y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hs : |Int.fract x + Int.fract y - 1| ≤ |x - y| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
      constructor <;> linarith
    calc
      _ ≤ 1 * |Int.fract x + Int.fract y - 1| :=
        mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _ ≤ |x - y| := by simpa only [one_mul] using hs

theorem bernoulli_lipschitz (x y : ℝ) :
    |bernoulli x - bernoulli y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · exact bernoulli_lipschitz_of_le h
  · rw [abs_sub_comm (bernoulli x) (bernoulli y), abs_sub_comm x y]
    exact bernoulli_lipschitz_of_le h

end AnnihilatorPNT

end
