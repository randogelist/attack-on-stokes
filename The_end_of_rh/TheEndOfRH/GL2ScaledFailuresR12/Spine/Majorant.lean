import Mathlib

/-!
# The polynomial majorant in §88, BX89

The argument applies to every nonnegative real trace parameter, including
the parameters at higher prime powers. The analytic estimates (272)–(274)
use additional facts about Euler series and character averages.
-/

set_option autoImplicit false

noncomputable section

namespace R07GL2.Scaled.R12.Majorant

def u : ℝ := 169 / 50

def w (x : ℝ) : ℝ := x ^ 2 - 3 * x + 1

def T (x : ℝ) : ℝ := w x * (w x + 2 - x)

def h (x : ℝ) : ℝ := x ^ 2 - u * x + Real.sqrt 3

def P (x : ℝ) : ℝ := 2 * h x ^ 2 - T x

def d3 : ℝ := 13 - 4 * u

def d4 : ℝ := 2 * u ^ 2 + 4 * Real.sqrt 3 - 27 + 4 * d3

def d2 : ℝ := 19 - 4 * u * Real.sqrt 3 - 4 * d3 + 3 * d4

def d0 : ℝ := 2 - d4 + d2

def tau : ℝ := 1 + 2 * (3 - u) ^ 2 + 2 * (2 - u + Real.sqrt 3) ^ 2

theorem sqrtThree_sq : (Real.sqrt 3) ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem sqrtThree_bounds :
    173205080 / 100000000 < Real.sqrt 3 ∧ Real.sqrt 3 < 173205081 / 100000000 := by
  constructor
  · by_contra hn
    have hle : Real.sqrt 3 ≤ 173205080 / 100000000 := le_of_not_gt hn
    have hs := mul_self_le_mul_self (Real.sqrt_nonneg (3 : ℝ)) hle
    rw [← pow_two (Real.sqrt 3), sqrtThree_sq] at hs
    norm_num at hs
  · by_contra hn
    have hle : (173205081 : ℝ) / 100000000 ≤ Real.sqrt 3 := le_of_not_gt hn
    have hs := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 173205081 / 100000000) hle
    rw [← pow_two (Real.sqrt 3), sqrtThree_sq] at hs
    norm_num at hs

theorem T_eq_quartic (x : ℝ) :
    T x = x ^ 4 - 7 * x ^ 3 + 16 * x ^ 2 - 13 * x + 3 := by
  unfold T w
  ring

def quadLead : ℝ := 7 - 2 * u

def quadMiddle : ℝ := u ^ 2 + 2 * Real.sqrt 3 - 16

def quadConst : ℝ := 13 - 2 * u * Real.sqrt 3

def quadratic (x : ℝ) : ℝ := quadLead * x ^ 2 + quadMiddle * x + quadConst

def discriminant : ℝ := quadMiddle ^ 2 - 4 * quadLead * quadConst

theorem h_sq_sub_T (x : ℝ) : h x ^ 2 - T x = x * quadratic x := by
  calc
    h x ^ 2 - T x = x * quadratic x + ((Real.sqrt 3) ^ 2 - 3) := by
      unfold h T w quadratic quadLead quadMiddle quadConst
      ring
    _ = x * quadratic x := by rw [sqrtThree_sq, sub_self, add_zero]

theorem quadLead_pos : 0 < quadLead := by
  norm_num [quadLead, u]

theorem discriminant_eq :
    discriminant = 127850721 / 6250000 - (7383 / 625) * Real.sqrt 3 := by
  calc
    discriminant =
        127850721 / 6250000 - (7383 / 625) * Real.sqrt 3 +
          4 * ((Real.sqrt 3) ^ 2 - 3) := by
      unfold discriminant quadMiddle quadLead quadConst u
      ring
    _ = 127850721 / 6250000 - (7383 / 625) * Real.sqrt 3 := by
      rw [sqrtThree_sq, sub_self, mul_zero, add_zero]

theorem discriminant_lt : discriminant < -(21 / 5000 : ℝ) := by
  rw [discriminant_eq]
  linarith only [sqrtThree_bounds.1]

theorem quadratic_pos (x : ℝ) : 0 < quadratic x := by
  have hid : 4 * quadLead * quadratic x =
      (2 * quadLead * x + quadMiddle) ^ 2 - discriminant := by
    unfold quadratic discriminant
    ring
  have hd : discriminant < 0 :=
    lt_trans discriminant_lt (by norm_num)
  have hp : 0 < 4 * quadLead * quadratic x := by
    rw [hid]
    exact sub_pos.mpr (lt_of_lt_of_le hd (sq_nonneg _))
  by_contra hn
  have ha : 0 ≤ 4 * quadLead := mul_nonneg (by norm_num) quadLead_pos.le
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hn))) hp

/-- Every nonnegative trace parameter satisfies the absolute majorization. -/
theorem abs_T_le_P {x : ℝ} (hx : 0 ≤ x) : |T x| ≤ P x := by
  have hdiff : 0 ≤ h x ^ 2 - T x := by
    rw [h_sq_sub_T]
    exact mul_nonneg hx (quadratic_pos x).le
  unfold P
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (h x)]
  · linarith only [hdiff]

theorem P_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P x :=
  le_trans (abs_nonneg _) (abs_T_le_P hx)

/-- Expansion in the trace polynomials used for the Euler logarithm. -/
theorem P_decomposition (x : ℝ) :
    P x = w x ^ 2 + d3 * x * (x - 2) ^ 2 + d4 * w x + d2 * (x - 1) + d0 := by
  calc
    P x = w x ^ 2 + d3 * x * (x - 2) ^ 2 + d4 * w x + d2 * (x - 1) + d0 +
        2 * ((Real.sqrt 3) ^ 2 - 3) := by
      simp only [P, h, T, w, d0, d2, d4, d3]
      ring
    _ = w x ^ 2 + d3 * x * (x - 2) ^ 2 + d4 * w x + d2 * (x - 1) + d0 := by
      rw [sqrtThree_sq, sub_self, mul_zero, add_zero]

theorem abs_T_le_decomposition {x : ℝ} (hx : 0 ≤ x) :
    |T x| ≤ w x ^ 2 + d3 * x * (x - 2) ^ 2 + d4 * w x + d2 * (x - 1) + d0 := by
  rw [← P_decomposition]
  exact abs_T_le_P hx

theorem d3_eq : d3 = -(13 / 25 : ℝ) := by norm_num [d3, u]

theorem d4_pos : 0 < d4 := by
  have hid : d4 = 4 * Real.sqrt 3 - 7789 / 1250 := by
    unfold d4 d3 u
    ring
  rw [hid]
  linarith only [sqrtThree_bounds.1]

theorem tau_eq : 1 + d3 + d0 = tau := by
  calc
    1 + d3 + d0 = tau - 2 * ((Real.sqrt 3) ^ 2 - 3) := by
      simp only [tau, d0, d2, d4, d3]
      ring
    _ = tau := by rw [sqrtThree_sq, sub_self, mul_zero, sub_zero]

theorem tau_eq_linear : tau = 6936 / 625 - (138 / 25) * Real.sqrt 3 := by
  calc
    tau = 6936 / 625 - (138 / 25) * Real.sqrt 3 +
        2 * ((Real.sqrt 3) ^ 2 - 3) := by
      unfold tau u
      ring
    _ = 6936 / 625 - (138 / 25) * Real.sqrt 3 := by
      rw [sqrtThree_sq, sub_self, mul_zero, add_zero]

theorem tau_bounds : 1536679 / 1000000 < tau ∧ tau < 1536680 / 1000000 := by
  rw [tau_eq_linear]
  constructor
  · linarith only [sqrtThree_bounds.2]
  · linarith only [sqrtThree_bounds.1]

/-- The strict numerical bound for the logarithmic coefficient in (274). -/
theorem tau_bound : 15 * tau + 1 < 1203 / 50 := by
  linarith only [tau_bounds.2]

end R07GL2.Scaled.R12.Majorant

end
