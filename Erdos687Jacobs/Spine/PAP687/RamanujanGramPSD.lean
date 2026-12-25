import Spine.PAP687.RamanujanLocalGram

/-!
PAP-687 prelean: quadratic-form positivity for the local
Ramanujan qI-J kernel on mean-zero coefficient vectors.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Local qI-J quadratic form. -/
def localGramQuadratic (q : ℝ) (v : B → ℂ) : ℂ :=
  ∑ b : B, ∑ b' : B,
    (localRamanujanGram q b b' : ℂ) * v b' * star (v b)

/-- Exact qI-J quadratic form identity. -/
theorem localGramQuadratic_eq
    (q : ℝ) (v : B → ℂ) :
    localGramQuadratic q v =
      (q : ℂ) * (∑ b : B, ‖v b‖ ^ 2) -
        (∑ b : B, v b) * star (∑ b : B, v b) := by
  classical
  unfold localGramQuadratic localRamanujanGram
  simp [Finset.sum_ite_eq', Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm, Complex.normSq_eq_norm_sq]

/-- The local Gram is positive semidefinite when q is nonnegative. -/
theorem localGramQuadratic_nonneg
    (q : ℝ) (hq : 0 ≤ q) (v : B → ℂ)
    (hmean : ∑ b : B, v b = 0) :
    0 ≤ (localGramQuadratic q v).re := by
  rw [localGramQuadratic_eq, hmean]
  simp
  positivity

end Erdos687Jacobs.Spine.PAP687
