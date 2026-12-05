import LanglandsAssembly.AHVRPNTFixedTailPolynomialBanachAbel

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryBlockBound

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailPolynomialBanachAbel

/-!
# Actual boundary L1 block bound

The generic polynomial-growth Banach-Abel estimate now receives the literal
critical-boundary L1 sequence.

For the frozen fixed-tail choice a=b0/2 and every b>=b0, the scalar Abel
coefficient is uniformly bounded:

  fixedTailCoefficient (b0/2) b <= 2 * 2^(b0/2),

so

  polynomialAbelCoefficient (b0/2) b <= 3 * 2^(b0/2) + 2.

Thus a subpolynomial boundary envelope at exponent b0/2 gives an actual
weighted boundary block estimate with exactly the frozen tail rate.

No RH-level or new arithmetic premise is introduced.
-/

/-- Uniform bound for the scalar quotient b/(b-b0/2) on b>=b0. -/
theorem FIXED_TAIL_HALF_COEFFICIENT_LE
    (b0 b : ℝ) (hb0 : 0 < b0) (hb : b0 ≤ b) :
    fixedTailCoefficient (b0 / 2) b ≤
      2 * (2 : ℝ) ^ (b0 / 2) := by
  have hbpos : 0 < b := hb0.trans_le hb
  have hden : 0 < b - b0 / 2 := by linarith
  have hratio : b / (b - b0 / 2) ≤ 2 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hp : 0 ≤ (2 : ℝ) ^ (b0 / 2) :=
    Real.rpow_nonneg (by norm_num) _
  unfold fixedTailCoefficient
  calc
    (2 : ℝ) ^ (b0 / 2) * b / (b - b0 / 2)
        = (2 : ℝ) ^ (b0 / 2) *
            (b / (b - b0 / 2)) := by ring
    _ ≤ (2 : ℝ) ^ (b0 / 2) * 2 :=
      mul_le_mul_of_nonneg_left hratio hp
    _ = 2 * (2 : ℝ) ^ (b0 / 2) := by ring

/-- Uniform polynomial-Abel constant on the entire strip b>=b0. -/
theorem POLYNOMIAL_ABEL_HALF_COEFFICIENT_LE
    (b0 b : ℝ) (hb0 : 0 < b0) (hb : b0 ≤ b) :
    polynomialAbelCoefficient (b0 / 2) b ≤
      3 * (2 : ℝ) ^ (b0 / 2) + 2 := by
  unfold polynomialAbelCoefficient
  have h :=
    FIXED_TAIL_HALF_COEFFICIENT_LE b0 b hb0 hb
  linarith

/-- The actual critical-boundary L1 block has the frozen fixed-tail decay. -/
theorem BOUNDARY_ABEL_BLOCK_FIXED_TAIL_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 C : ℝ)
    (hb0 : 0 < b0) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ,
        scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (b : ℝ) (hb : b0 ≤ b)
    (m N : ℕ) :
    ‖boundaryAbelBlock χ T b m N‖ ≤
      C * (3 * (2 : ℝ) ^ (b0 / 2) + 2) *
        tailRate b0 (m + 1) := by
  have ha : 0 ≤ b0 / 2 := by linarith
  have hbpos : 0 < b := hb0.trans_le hb
  have hab : b0 / 2 < b := by linarith
  have hA :
      ∀ n : ℕ,
        ‖boundaryL1 χ T n‖ ≤
          C * Real.rpow ((n + 2 : ℕ) : ℝ) (b0 / 2) :=
    boundaryL1_norm_le_of_scaled
      χ T (b0 / 2) C hscaled
  have hgeneric :=
    norm_boundary_weighted_increment_block_poly_le
      (boundaryL1 χ T) C (b0 / 2) b
      hC ha hbpos hab hA m N
  have hcoef :=
    POLYNOMIAL_ABEL_HALF_COEFFICIENT_LE
      b0 b hb0 hb
  have hstart :=
    FIXED_TAIL_START_POWER_LE_TARGET
      b0 b (((m + 2 : ℕ) : ℝ))
      hb0 hb (by positivity)
  have hK :
      0 ≤ 3 * (2 : ℝ) ^ (b0 / 2) + 2 := by
    have hp : 0 ≤ (2 : ℝ) ^ (b0 / 2) :=
      Real.rpow_nonneg (by norm_num) _
    linarith
  calc
    ‖boundaryAbelBlock χ T b m N‖
        ≤ C * polynomialAbelCoefficient (b0 / 2) b *
            Real.rpow ((m + 2 : ℕ) : ℝ) (b0 / 2 - b) :=
      hgeneric
    _ ≤ C * (3 * (2 : ℝ) ^ (b0 / 2) + 2) *
          Real.rpow ((m + 2 : ℕ) : ℝ) (b0 / 2 - b) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoef hC)
        (Real.rpow_nonneg (by positivity) _)
    _ ≤ C * (3 * (2 : ℝ) ^ (b0 / 2) + 2) *
          Real.rpow ((m + 2 : ℕ) : ℝ) (-(b0 / 2)) :=
      mul_le_mul_of_nonneg_left hstart
        (mul_nonneg hC hK)
    _ = C * (3 * (2 : ℝ) ^ (b0 / 2) + 2) *
          tailRate b0 (m + 1) := by
      simp only [tailRate]
      congr 2
      · norm_cast
        omega
      · ring

end AHVRPNTFixedTailBoundaryBlockBound
end LanglandsAssembly
