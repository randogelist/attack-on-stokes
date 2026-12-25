import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: split the local qI-J Gram into constant and
mean-zero modes. The finite cardinality and mean-zero conditions
are explicit.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Constant-mode coefficient of a finite vector. -/
def constantModeCoefficient (v : B → ℂ) : ℂ :=
  (∑ b : B, v b) / (Fintype.card B : ℂ)

/-- Mean-zero projection obtained by subtracting the constant mode. -/
def meanZeroProjection (v : B → ℂ) : B → ℂ :=
  fun b => v b - constantModeCoefficient v

/-- The projected vector has zero total sum when the cardinality
is nonzero. -/
theorem meanZeroProjection_sum
    (v : B → ℂ) (hcard : (Fintype.card B : ℂ) ≠ 0) :
    (∑ b : B, meanZeroProjection v b) = 0 := by
  classical
  unfold meanZeroProjection constantModeCoefficient
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- The local qI-J Gram annihilates the constant vector. -/
theorem localGram_constant_zero
    (q : ℝ) (b : B)
    (hcard : (Fintype.card B : ℝ) = q) :
    localRamanujanGramAction q (fun _ => 1) b = 0 := by
  rw [localRamanujanGramAction_eq]
  simp [hcard]
  
end Erdos687Jacobs.Spine.PAP687
