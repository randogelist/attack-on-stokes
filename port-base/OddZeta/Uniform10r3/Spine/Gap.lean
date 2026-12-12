import Mathlib

/-!
The degree-four Fourier coefficients and the polynomial comparison of the
uniform odd-zeta draft, pages 4 and 8. The four logarithm bounds are explicit
inputs. All rounded polynomial inequalities below are exact over the reals.
-/


noncomputable section

namespace UniformOddZeta

def d : ℝ := 7 / 10
def C (x : ℝ) : ℝ := (x * d - 1) / 2

/-- Power-series coefficients after factoring out the binomial multiplicities. -/
def U1 (x : ℝ) : ℝ := (x * d ^ 3 - 1) / (1 * 3 * 4)
def U2 (x : ℝ) : ℝ := (x * d ^ 5 - 1) / (2 * 5 * 4 ^ 2)
def U3 (x : ℝ) : ℝ := (x * d ^ 7 - 1) / (3 * 7 * 4 ^ 3)
def U4 (x : ℝ) : ℝ := (x * d ^ 9 - 1) / (4 * 9 * 4 ^ 4)

def b0 (x : ℝ) : ℝ := 2 * U1 x + 6 * U2 x + 20 * U3 x + 70 * U4 x
def b1 (x : ℝ) : ℝ := U1 x + 4 * U2 x + 15 * U3 x + 56 * U4 x
def b2 (x : ℝ) : ℝ := U2 x + 6 * U3 x + 28 * U4 x
def b3 (x : ℝ) : ℝ := U3 x + 8 * U4 x
def b4 (x : ℝ) : ℝ := U4 x

def T (x : ℝ) : ℝ :=
  C x * b0 x + (b1 x ^ 2 + 2 * b2 x ^ 2 + 3 * b3 x ^ 2 + 4 * b4 x ^ 2) / 2

def Pstar (x : ℝ) : ℝ :=
  (49 * x ^ 2 / 200 - 7 * x / 10) * Real.log (20 / 7)
    - 49 * x ^ 2 / 200 * Real.log 2 + 289 * x / 400 * Real.log (17 / 7)
    + 9 * x / 400 * Real.log (7 / 3)
    + 147 * x ^ 2 / 800 - 75 * x / 64 + 1459 / 1280

/- Separate the four signed errors and three strictly positive rounding margins. -/
set_option maxHeartbeats 900000 in
theorem Pstar_lower (x : ℝ) (hx : 10 / 3 ≤ x)
    (h1 : (10498 : ℝ) / 10000 < Real.log (20 / 7))
    (h2 : Real.log 2 < 6932 / 10000)
    (h3 : (8873 : ℝ) / 10000 < Real.log (17 / 7))
    (h4 : (8472 : ℝ) / 10000 < Real.log (7 / 3)) :
    (-3075 + 560847 * (x - 10 / 3) + 271116 * (x - 10 / 3) ^ 2) / 1000000 <
      Pstar x := by
  let z := x - 10 / 3
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have hpos : 0 < x := by linarith only [hx]
  have hcoef : 0 < 49 * x - 140 := by linarith only [hx]
  have e1 := sub_pos.mpr h1
  have e2 := sub_pos.mpr h2
  have e3 := sub_pos.mpr h3
  have e4 := sub_pos.mpr h4
  have heq : Pstar x - (-3075 + 560847 * z + 271116 * z ^ 2) / 1000000 =
      x * (49 * x - 140) / 200 * (Real.log (20 / 7) - 10498 / 10000) +
      49 * x ^ 2 / 200 * (6932 / 10000 - Real.log 2) +
      289 * x / 400 * (Real.log (17 / 7) - 8873 / 10000) +
      9 * x / 400 * (Real.log (7 / 3) - 8472 / 10000) +
      1 / 1440000 + 11 / 12000000 * z + 1 / 1000000 * z ^ 2 := by
    unfold Pstar
    dsimp only [z]
    ring
  apply sub_pos.mp
  change 0 < Pstar x - (-3075 + 560847 * z + 271116 * z ^ 2) / 1000000
  rw [heq]
  positivity

set_option maxHeartbeats 1600000 in
theorem T_upper (x : ℝ) (hx : 10 / 3 ≤ x) :
    T x < (-6494 + 39396 * (x - 10 / 3) + 23330 * (x - 10 / 3) ^ 2) / 1000000 := by
  let z := x - 10 / 3
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have heq : (-6494 + 39396 * z + 23330 * z ^ 2) / 1000000 - T x =
      2510848078425395951 / 7491236659200000000000000 +
      29605261278803999 / 254803968000000000000000 * z +
      1483254264042803999 / 1698693120000000000000000 * z ^ 2 := by
    dsimp only [T, C, b0, b1, b2, b3, b4, U1, U2, U3, U4, d, z]
    ring
  apply sub_pos.mp
  change 0 < (-6494 + 39396 * z + 23330 * z ^ 2) / 1000000 - T x
  rw [heq]
  positivity

theorem gap_polynomial (x : ℝ) (hx : 10 / 3 ≤ x)
    (h1 : (10498 : ℝ) / 10000 < Real.log (20 / 7))
    (h2 : Real.log 2 < 6932 / 10000)
    (h3 : (8873 : ℝ) / 10000 < Real.log (17 / 7))
    (h4 : (8472 : ℝ) / 10000 < Real.log (7 / 3)) :
    (3419 + 521451 * (x - 10 / 3) + 247786 * (x - 10 / 3) ^ 2) / 1000000 <
      Pstar x - T x := by
  linarith only [Pstar_lower x hx h1 h2 h3 h4, T_upper x hx]

theorem gap (x : ℝ) (hx : 10 / 3 ≤ x)
    (h1 : (10498 : ℝ) / 10000 < Real.log (20 / 7))
    (h2 : Real.log 2 < 6932 / 10000)
    (h3 : (8873 : ℝ) / 10000 < Real.log (17 / 7))
    (h4 : (8472 : ℝ) / 10000 < Real.log (7 / 3)) :
    3419 / 1000000 < Pstar x - T x := by
  linarith only [gap_polynomial x hx h1 h2 h3 h4, hx, sq_nonneg (x - 10 / 3)]

end UniformOddZeta
