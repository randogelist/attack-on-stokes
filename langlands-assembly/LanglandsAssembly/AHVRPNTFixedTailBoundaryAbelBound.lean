import LanglandsAssembly.AHVRPNTFixedTailBoundaryAbelIdentity

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailBoundaryAbelBound

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailKernel
open AHVRPNTFixedTailBoundaryAbelIdentity

/-!
# Norm receiving bound for the AHVRPNT boundary Abel block

This module takes the exact Banach-valued summation-by-parts identity and
applies only the triangle inequality plus the scaledBoundaryNorm growth
hypothesis.

The resulting bound is expressed through the scalar fixedTailStep kernel.
No asymptotic simplification is hidden here.
-/

open Finset

/-- Polynomial envelope inherited directly from scaledBoundaryNorm. -/
def boundaryGrowth (a : ℝ) (n : ℕ) : ℝ :=
  Real.rpow ((n + 2 : ℕ) : ℝ) a

theorem boundaryGrowth_nonneg (a : ℝ) (n : ℕ) :
    0 ≤ boundaryGrowth a n :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem boundaryL1_norm_le_growth
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a C : ℝ)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T a X ≤ C)
    (n : ℕ) :
    ‖boundaryL1 χ T n‖ ≤ C * boundaryGrowth a n := by
  simpa [boundaryGrowth] using
    boundaryL1_norm_le_of_scaled χ T a C hscaled n

/-- Raw norm bound after exact Banach-valued summation by parts. -/
theorem BOUNDARY_ABEL_BLOCK_NORM_LE_RAW
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T a b C : ℝ)
    (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T a X ≤ C)
    (m N : ℕ) :
    ‖boundaryAbelBlock χ T b m N‖ ≤
      boundaryWeight b (m + (N - 1)) *
        (C * boundaryGrowth a (m + N) +
          C * boundaryGrowth a m) +
      ∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m) := by
  rw [boundaryAbelBlock_by_parts]
  calc
    ‖boundaryWeight b (m + (N - 1)) •
          (boundaryL1 χ T (m + N) - boundaryL1 χ T m) +
        ∑ i ∈ range (N - 1),
          fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
            (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m)‖
        ≤
      ‖boundaryWeight b (m + (N - 1)) •
          (boundaryL1 χ T (m + N) - boundaryL1 χ T m)‖ +
      ‖∑ i ∈ range (N - 1),
          fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
            (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m)‖ :=
      norm_add_le _ _
    _ ≤
      boundaryWeight b (m + (N - 1)) *
        (C * boundaryGrowth a (m + N) +
          C * boundaryGrowth a m) +
      ∑ i ∈ range (N - 1),
        fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
          (C * boundaryGrowth a (m + i + 1) +
            C * boundaryGrowth a m) := by
      apply add_le_add
      · rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (powerWeight_nonneg b _)]
        apply mul_le_mul_of_nonneg_left _ (powerWeight_nonneg b _)
        exact (norm_sub_le _ _).trans
          (add_le_add
            (boundaryL1_norm_le_growth χ T a C hscaled (m + N))
            (boundaryL1_norm_le_growth χ T a C hscaled m))
      · calc
          ‖∑ i ∈ range (N - 1),
              fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
                (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m)‖
              ≤
            ∑ i ∈ range (N - 1),
              ‖fixedTailStep b ((m + i + 2 : ℕ) : ℝ) •
                (boundaryL1 χ T (m + i + 1) - boundaryL1 χ T m)‖ :=
            norm_sum_le _ _
          _ ≤
            ∑ i ∈ range (N - 1),
              fixedTailStep b ((m + i + 2 : ℕ) : ℝ) *
                (C * boundaryGrowth a (m + i + 1) +
                  C * boundaryGrowth a m) := by
            apply sum_le_sum
            intro i hi
            have hx :
                0 < ((m + i + 2 : ℕ) : ℝ) := by positivity
            have hs :
                0 ≤ fixedTailStep b ((m + i + 2 : ℕ) : ℝ) :=
              fixedTailStep_nonneg b _ hb hx
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
            apply mul_le_mul_of_nonneg_left _ hs
            exact (norm_sub_le _ _).trans
              (add_le_add
                (boundaryL1_norm_le_growth χ T a C hscaled (m + i + 1))
                (boundaryL1_norm_le_growth χ T a C hscaled m))

end AHVRPNTFixedTailBoundaryAbelBound
end LanglandsAssembly
