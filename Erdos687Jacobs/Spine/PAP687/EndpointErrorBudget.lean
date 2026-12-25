import Spine.PAP687.FiniteRank

/-!
PAP-687 prelean: endpoint-kernel approximation error budget.

A uniform pointwise envelope is explicit data. This avoids
silently assuming that the finite index types are nonempty.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Uniform entrywise envelope for a finite kernel error. -/
structure KernelErrorEnvelope (E : A → B → ℂ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  entry_le : ∀ a b, ‖E a b‖ ≤ bound

/-- The pointwise envelope gives a finite bilinear pairing bound. -/
theorem kernelError_pairing_bound
    (E : A → B → ℂ) (u : A → ℂ) (v : B → ℂ)
    (H : KernelErrorEnvelope E) :
    ‖bilinearPairing E u v‖ ≤
      H.bound * (∑ a : A, ‖u a‖) * (∑ b : B, ‖v b‖) := by
  classical
  unfold bilinearPairing
  calc
    ‖∑ a : A, ∑ b : B, u a * E a b * v b‖
      ≤ ∑ a : A, ∑ b : B, ‖u a * E a b * v b‖ := by
        apply norm_sum_le_of_le
        intro a ha
        apply norm_sum_le_of_le
        intro b hb
        exact le_rfl
    _ ≤ ∑ a : A, ∑ b : B,
        ‖u a‖ * H.bound * ‖v b‖ := by
          refine Finset.sum_le_sum fun a ha => ?_
          refine Finset.sum_le_sum fun b hb => ?_
          rw [norm_mul, norm_mul]
          calc
            ‖u a‖ * ‖E a b‖ * ‖v b‖
                ≤ ‖u a‖ * H.bound * ‖v b‖ := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (H.entry_le a b)
                        (norm_nonneg _)) (norm_nonneg _)
            _ = ‖u a‖ * H.bound * ‖v b‖ := rfl
    _ = H.bound * (∑ a : A, ‖u a‖) * (∑ b : B, ‖v b‖) := by
          simp_rw [mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          ring

end Erdos687Jacobs.Spine.PAP687
