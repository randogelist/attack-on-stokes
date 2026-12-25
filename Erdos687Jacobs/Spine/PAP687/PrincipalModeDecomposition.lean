import Spine.PAP687.PrincipalModeSplit

/-!
PAP-687 prelean: exact constant plus mean-zero decomposition.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B]

/-- The constant vector associated with a coefficient. -/
def constantModeVector (v : B → ℂ) : B → ℂ :=
  fun _ => constantModeCoefficient v

/-- Exact reconstruction from constant and mean-zero components. -/
theorem constant_add_meanZero
    (v : B → ℂ) :
    (fun b => constantModeVector v b + meanZeroProjection v b) = v := by
  funext b
  simp [constantModeVector, meanZeroProjection]

/-- The constant mode is the normalized total sum. -/
theorem sum_constantModeVector
    (v : B → ℂ)
    (hcard : (Fintype.card B : ℂ) ≠ 0) :
    (∑ b : B, constantModeVector v b) = ∑ b : B, v b := by
  classical
  unfold constantModeVector constantModeCoefficient
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Erdos687Jacobs.Spine.PAP687
