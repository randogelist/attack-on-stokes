import LanglandsAssembly.AHVRPNTCompactCorrection
import LanglandsAssembly.AHVRPNTFixedTailPrincipalErrorBlockBound

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTMovingAbelUniformBase

open Finset
open AHVRPNTSharpCutoff
open AHVRPNTFixedResponseL1
open AHVRPNTFixedTailPrincipalErrorL1
open AHVRPNTFixedTailL1BlockIdentity
open AHVRPNTFixedTailPrincipalErrorBlockBound

/-!
# Principal-cell part of the moving-Abel readout

The shared width and compact-completion bounds are re-exported from
`AHVRPNTCompactCorrection`. The principal-error estimate below retains
its original declaration and proof.
-/

/-- The entire moving principal-cell block is uniformly bounded in the cutoff. -/
theorem MOVING_PRINCIPAL_ERROR_BLOCK_BOUND
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T : ℝ) (hT : 0 < T)
    (X N : ℕ) (hX : 2 ≤ X) :
    ‖principalErrorBlock χ T (width X)
        (WIDTH_POS_OF_TWO_LE X hX) 0 N‖ ≤
      6 * T * width 2 := by
  let b : ℝ := width X
  have hb : 0 < b := WIDTH_POS_OF_TWO_LE X hX
  have hb2 : b ≤ width 2 := WIDTH_LE_WIDTH_TWO X hX
  have hsum :
      ‖principalErrorBlock χ T b hb 0 N‖ ≤
        (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
    unfold principalErrorBlock
    calc
      ‖∑ i ∈ range N,
          principalErrorL1 χ T b hb i‖
          ≤ ∑ i ∈ range N,
              ‖principalErrorL1 χ T b hb i‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range N,
          (2 * T) *
            (b * Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        apply sum_le_sum
        intro i hi
        exact norm_principalErrorL1_le
          χ T b hT hb i
      _ = (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := by
        rw [← mul_sum]
        ring
  have hscalar :=
    PRINCIPAL_RPOW_BLOCK_SUM_LE b hb 0 N
  have hsum3 :
      (∑ i ∈ range N,
        Real.rpow ((i + 1 : ℕ) : ℝ)
          (-b - (3 / 2 : ℝ))) ≤ 3 := by
    simpa using hscalar
  calc
    ‖principalErrorBlock χ T b hb 0 N‖
        ≤ (2 * T * b) *
          (∑ i ∈ range N,
            Real.rpow ((i + 1 : ℕ) : ℝ)
              (-b - (3 / 2 : ℝ))) := hsum
    _ ≤ (2 * T * b) * 3 :=
      mul_le_mul_of_nonneg_left hsum3 (by positivity)
    _ = 6 * T * b := by ring
    _ ≤ 6 * T * width 2 := by
      exact mul_le_mul_of_nonneg_left hb2 (by positivity)

end AHVRPNTMovingAbelUniformBase
end LanglandsAssembly
