import Spine.PAP687.FiniteRank

/-!
PAP-687 prelean: endpoint-kernel approximation error budget.

The finite-rank approximation and its uniform error envelope are
explicit inputs. This module transfers the pointwise kernel error
to a bilinear pairing bound.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B : Type*}
variable [Fintype A] [Fintype B]

/-- Supremum envelope for a finite endpoint-kernel error. -/
def kernelErrorEnvelope (E : A → B → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun x : A × B => ‖E x.1 x.2‖)

/-- The envelope bounds every matrix entry. -/
theorem kernelError_entry_le
    (E : A → B → ℂ) (x : A) (y : B) :
    ‖E x y‖ ≤ kernelErrorEnvelope E := by
  unfold kernelErrorEnvelope
  exact Finset.le_sup' _ (Finset.mem_univ (x, y))

/-- Pointwise error envelope gives a simple finite bilinear bound. -/
theorem kernelError_pairing_bound
    (E : A → B → ℂ) (u : A → ℂ) (v : B → ℂ) :
    ‖bilinearPairing E u v‖ ≤
      kernelErrorEnvelope E *
        (∑ x : A, ‖u x‖) *
        (∑ y : B, ‖v y‖) := by
  classical
  unfold bilinearPairing
  calc
    ‖∑ x : A, ∑ y : B, u x * E x y * v y‖
      ≤ ∑ x : A, ∑ y : B, ‖u x * E x y * v y‖ :=
        norm_sum_le_of_le _ (fun x hx =>
          norm_sum_le_of_le _ (fun y hy => le_rfl))
    _ ≤ ∑ x : A, ∑ y : B,
        ‖u x‖ * kernelErrorEnvelope E * ‖v y‖ := by
          refine Finset.sum_le_sum fun x hx => ?_
          refine Finset.sum_le_sum fun y hy => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (kernelError_entry_le E x y) (norm_nonneg _))
            (norm_nonneg _)
    _ = kernelErrorEnvelope E *
        (∑ x : A, ‖u x‖) * (∑ y : B, ‖v y‖) := by
          simp_rw [mul_assoc]
          rw [Finset.sum_mul, Finset.mul_sum]
          ring

end Erdos687Jacobs.Spine.PAP687
