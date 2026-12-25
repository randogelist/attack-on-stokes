import Spine.PAP687.RankTruncation
import Spine.PAP687.HilbertSchmidtBudget

/-!
PAP-687 prelean: finite rank-tail error budget.

The pointwise truncation envelope is supplied as explicit data;
this module propagates it to a finite matrix energy bound.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {A B ι : Type*}
variable [Fintype A] [Fintype B] [Fintype ι]

/-- Finite squared entrywise error mass. -/
def truncationErrorEnergy
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ) : ℝ :=
  ∑ a : A, ∑ b : B,
    ‖truncationError W J left right a b‖ ^ 2

/-- A uniform entrywise error epsilon bounds the total HS energy
by the number of matrix entries times epsilon squared. -/
theorem truncationErrorEnergy_le
    (W : A → B → ℂ)
    (J : Finset ι) (left : ι → A → ℂ) (right : ι → B → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herror : ∀ a b,
      ‖truncationError W J left right a b‖ ≤ ε) :
    truncationErrorEnergy W J left right ≤
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ε ^ 2 := by
  classical
  unfold truncationErrorEnergy
  calc
    _ ≤ ∑ a : A, ∑ b : B, ε ^ 2 := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact sq_le_sq₀ (norm_nonneg _) (herror a b) hε
    _ = (Fintype.card A : ℝ) * (Fintype.card B : ℝ) * ε ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Erdos687Jacobs.Spine.PAP687
