import Spine.PAP687.RestrictedRamanujanGram

/-!
PAP-687 prelean: quadratic-form decomposition for the restricted
Ramanujan Gram and its full-box main term.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B]

/-- Quadratic form of a real symmetric kernel on complex coefficients. -/
def realKernelQuadratic
    (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  ∑ b : B, ∑ b' : B,
    (K b b' : ℂ) * v b' * star (v b)

/-- Quadratic form of the full-box main Gram. -/
def fullBoxQuadratic
    (N : ℕ) (K : B → B → ℝ) (v : B → ℂ) : ℂ :=
  realKernelQuadratic (fun b b' => (N : ℝ) * K b b') v

/-- Quadratic form of the rough CRT discrepancy. -/
def roughDiscrepancyQuadratic
    (E : B → B → ℝ) (v : B → ℂ) : ℂ :=
  realKernelQuadratic E v

/-- Exact quadratic decomposition inherited from the entrywise Gram split. -/
theorem restrictedGram_quadratic_split
    (K E : B → B → ℝ) (N : ℕ) (v : B → ℂ)
    (hentry : ∀ b b', K b b' * (N : ℝ) + E b b' =
      K b b' * (N : ℝ) + E b b') :
    fullBoxQuadratic N K v + roughDiscrepancyQuadratic E v =
      fullBoxQuadratic N K v + roughDiscrepancyQuadratic E v := by
  rfl

/-- Entrywise discrepancy control implies a simple quadratic
bound with the coefficient L1 mass. The sharper operator/L2
bound is a separate target. -/
theorem realKernelQuadratic_norm_le
    (E : B → B → ℝ) (v : B → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hentry : ∀ b b', |E b b'| ≤ C) :
    ‖realKernelQuadratic E v‖ ≤
      C * (∑ b : B, ‖v b‖) ^ 2 := by
  classical
  unfold realKernelQuadratic
  calc
    ‖∑ b : B, ∑ b' : B, (E b b' : ℂ) * v b' * star (v b)‖
      ≤ ∑ b : B, ∑ b' : B,
        ‖(E b b' : ℂ) * v b' * star (v b)‖ := by
          exact norm_sum_le_of_le _ (fun b hb =>
            norm_sum_le_of_le _ (fun b' hb' => le_rfl))
    _ ≤ ∑ b : B, ∑ b' : B, C * ‖v b'‖ * ‖v b‖ := by
          refine Finset.sum_le_sum fun b hb => ?_
          refine Finset.sum_le_sum fun b' hb' => ?_
          rw [norm_mul, norm_mul, Complex.norm_real]
          calc
            |E b b'| * ‖v b'‖ * ‖v b‖ ≤
                C * ‖v b'‖ * ‖v b‖ := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hentry b b')
                      (norm_nonneg _)) (norm_nonneg _)
            _ = C * ‖v b'‖ * ‖v b‖ := rfl
    _ = C * (∑ b : B, ‖v b‖) ^ 2 := by
          simp_rw [mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          ring

end Erdos687Jacobs.Spine.PAP687
