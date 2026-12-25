import Mathlib

/-!
PAP-687 prelean: one-prime local Ramanujan Gram matrix.

The local kernel qI-J is defined exactly. Its arithmetic
identification with additive Ramanujan sums is a separate adapter.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Local qI-J Gram kernel, for a scalar q. -/
def localRamanujanGram (q : ℝ) (b b' : B) : ℝ :=
  if b = b' then q - 1 else -1

/-- The qI-J kernel is exactly q times the identity minus the
constant kernel. -/
theorem localRamanujanGram_eq
    (q : ℝ) (b b' : B) :
    localRamanujanGram q b b' =
      q * (if b = b' then 1 else 0) - 1 := by
  by_cases h : b = b' <;> simp [localRamanujanGram, h]

/-- Action of the local Gram kernel on a coefficient vector. -/
def localRamanujanGramAction
    (q : ℝ) (v : B → ℂ) (b : B) : ℂ :=
  ∑ b' : B, (localRamanujanGram q b b' : ℂ) * v b'

/-- Exact qI-J action formula. -/
theorem localRamanujanGramAction_eq
    (q : ℝ) (v : B → ℂ) (b : B) :
    localRamanujanGramAction q v b =
      (q : ℂ) * v b - ∑ b' : B, v b' := by
  classical
  unfold localRamanujanGramAction localRamanujanGram
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_const_zero, zero_mul, one_mul]
  ring

/-- Mean-zero vectors are eigenvectors with eigenvalue q. -/
theorem localRamanujanGramAction_meanZero
    (q : ℝ) (v : B → ℂ) (b : B)
    (hmean : ∑ b' : B, v b' = 0) :
    localRamanujanGramAction q v b = (q : ℂ) * v b := by
  rw [localRamanujanGramAction_eq, hmean, sub_zero]

end Erdos687Jacobs.Spine.PAP687
