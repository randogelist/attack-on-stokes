import Mathlib

/-!
Finite algebra in the reciprocal Vandermonde estimate.
The variables a, b, c, d are the four polynomial coefficients after
division by 4, 16, 64, 256 respectively. The size parameter N is r M.
-/
noncomputable section

namespace UniformOddZeta.Fourier

open Real
open scoped BigOperators

set_option maxHeartbeats 600000

/-- The algebraic regularization inequality for a pair of chords. -/
theorem regularized_pair (ρ A B X Y : ℝ) (hr : 0 ≤ ρ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ex : X ^ 2 = (1 - ρ) ^ 2 + ρ * A ^ 2)
    (ey : Y ^ 2 = (1 - ρ) ^ 2 + ρ * B ^ 2) :
    (1 - ρ) ^ 2 + ρ * A * B ≤ X * Y := by
  have hs : (X * Y) ^ 2 - ((1 - ρ) ^ 2 + ρ * A * B) ^ 2 =
      ρ * ((1 - ρ) * (A - B)) ^ 2 := by
    rw [mul_pow, ex, ey]
    ring
  have hd : 0 ≤ (X * Y) ^ 2 - ((1 - ρ) ^ 2 + ρ * A * B) ^ 2 := by
    rw [hs]
    exact mul_nonneg hr (sq_nonneg _)
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg
    (lt_of_le_of_lt (mul_nonneg hx hy) h) (mul_nonneg hx hy))
  linarith only [hp, hd]

/-- Product of the two squared chord lengths via the cosine coordinates. -/
theorem chord_identity (x y : ℝ) :
    (2 - 2 * cos (x + y)) * (2 - 2 * cos (x - y)) =
      (4 * ((1 + cos x) / 2 - (1 + cos y) / 2)) ^ 2 := by
  rw [cos_add, cos_sub]
  have h : (sin x * sin y) ^ 2 = (1 - cos x ^ 2) * (1 - cos y ^ 2) := by
    rw [mul_pow, Real.sin_sq, Real.sin_sq]
  linear_combination -4 * h

def poly (a b c d t : ℝ) : ℝ :=
  4 * a * t + 16 * b * t ^ 2 + 64 * c * t ^ 3 + 256 * d * t ^ 4

def coeff0 (a b c d : ℝ) : ℝ := 2 * a + 6 * b + 20 * c + 70 * d
def coeff1 (a b c d : ℝ) : ℝ := a + 4 * b + 15 * c + 56 * d
def coeff2 (b c d : ℝ) : ℝ := b + 6 * c + 28 * d
def coeff3 (c d : ℝ) : ℝ := c + 8 * d

def energy (a b c d C : ℝ) : ℝ :=
  C * coeff0 a b c d + (coeff1 a b c d ^ 2 + 2 * coeff2 b c d ^ 2 +
    3 * coeff3 c d ^ 2 + 4 * d ^ 2) / 2

/-- Fourier expansion of the quartic at the reciprocal cosine coordinate. -/
theorem four_modes (a b c d θ : ℝ) :
    poly a b c d ((1 + cos θ) / 2) =
      coeff0 a b c d + 2 * coeff1 a b c d * cos θ +
        2 * coeff2 b c d * cos (2 * θ) + 2 * coeff3 c d * cos (3 * θ) +
          2 * d * cos (4 * θ) := by
  have h4 : cos (4 * θ) = 2 * (2 * cos θ ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h4, Real.cos_two_mul, Real.cos_three_mul]
  unfold poly coeff0 coeff1 coeff2 coeff3
  ring

/-- Exact one-mode square loss. -/
theorem mode_loss (N b u j : ℝ) (hj : 0 < j) :
    2 * N * b * u - 2 * u ^ 2 / j ≤ N ^ 2 * j * b ^ 2 / 2 := by
  have he : N ^ 2 * j * b ^ 2 / 2 - (2 * N * b * u - 2 * u ^ 2 / j) =
      (N * j * b - 2 * u) ^ 2 / (2 * j) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (sq_nonneg _) (by positivity)

def penalty (u v w z : ℝ) : ℝ :=
  2 * u ^ 2 + 2 * v ^ 2 / 2 + 2 * w ^ 2 / 3 + 2 * z ^ 2 / 4

/-- Four completed squares, preserving the exact finite size correction. -/
theorem combine (a b c d C N K u v w z : ℝ) :
    N * (K * coeff0 a b c d + 2 * coeff1 a b c d * u +
      2 * coeff2 b c d * v + 2 * coeff3 c d * w + 2 * d * z) -
        penalty u v w z ≤
      N ^ 2 * energy a b c d C + N * (K - C * N) * coeff0 a b c d := by
  unfold penalty energy
  have h₁ := mode_loss N (coeff1 a b c d) u 1 (by norm_num)
  have h₂ := mode_loss N (coeff2 b c d) v 2 (by norm_num)
  have h₃ := mode_loss N (coeff3 c d) w 3 (by norm_num)
  have h₄ := mode_loss N d z 4 (by norm_num)
  linear_combination h₁ + h₂ + h₃ + h₄

/-- Input the finite Vandermonde bound with its explicit error.
No sign or spacing hypothesis is imposed on the nodes here. -/
theorem finite_weight_bound {ι : Type*} (s : Finset ι) (θ : ι → ℝ)
    (a b c d C N L E : ℝ)
    (hv : L ≤ -(s.card : ℝ) ^ 2 * log 4 -
      penalty (∑ i ∈ s, cos (θ i)) (∑ i ∈ s, cos (2 * θ i))
        (∑ i ∈ s, cos (3 * θ i)) (∑ i ∈ s, cos (4 * θ i)) + E) :
    L + N * (∑ i ∈ s, poly a b c d ((1 + cos (θ i)) / 2)) ≤
      -(s.card : ℝ) ^ 2 * log 4 + N ^ 2 * energy a b c d C +
        N * ((s.card : ℝ) - C * N) * coeff0 a b c d + E := by
  have he := combine a b c d C N (s.card : ℝ) (∑ i ∈ s, cos (θ i))
    (∑ i ∈ s, cos (2 * θ i)) (∑ i ∈ s, cos (3 * θ i))
    (∑ i ∈ s, cos (4 * θ i))
  simp only [four_modes, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  linear_combination hv + he

end UniformOddZeta.Fourier
