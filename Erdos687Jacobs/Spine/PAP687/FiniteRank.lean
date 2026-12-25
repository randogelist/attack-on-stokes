import Mathlib

/-!
PAP-687 downstream prelean: finite-rank bilinear kernel interface.

This module contains only finite algebra. It does not assert the
PAP-specific separation of the floor-endpoint weight. That analytic
factorization is the remaining WX obligation.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {α β ι : Type*}
variable [Fintype α] [Fintype β] [Fintype ι]
variable [DecidableEq α] [DecidableEq β] [DecidableEq ι]

/-- Finite bilinear pairing associated with a kernel. -/
def bilinearPairing (W : α → β → ℂ) (u : α → ℂ) (v : β → ℂ) : ℂ :=
  ∑ a, ∑ b, u a * W a b * v b

/-- A rank-one kernel factors exactly through its two coefficient vectors. -/
theorem bilinearPairing_rankOne
    (u : α → ℂ) (v : β → ℂ) (a : α → ℂ) (b : β → ℂ) :
    bilinearPairing (fun x y => a x * b y) u v =
      (∑ x, u x * a x) * (∑ y, b y * v y) := by
  classical
  simp [bilinearPairing, Finset.mul_sum, Finset.sum_mul,
    mul_assoc, mul_left_comm, mul_comm]

/-- Finite-rank kernel, with the rank index explicit. -/
def finiteRankKernel (A : ι → α → ℂ) (B : ι → β → ℂ) :
    α → β → ℂ :=
  fun x y => ∑ j, A j x * B j y

/-- Exact factorization of a finite-rank bilinear kernel. -/
theorem bilinearPairing_finiteRank
    (u : α → ℂ) (v : β → ℂ)
    (A : ι → α → ℂ) (B : ι → β → ℂ) :
    bilinearPairing (finiteRankKernel A B) u v =
      ∑ j, (∑ x, u x * A j x) * (∑ y, B j y * v y) := by
  classical
  simp [bilinearPairing, finiteRankKernel, Finset.mul_sum,
    Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]

/-- Pointwise decomposition interface: the residual kernel is kept explicit. -/
structure KernelDecomposition
    (W : α → β → ℂ) where
  rank : ℕ
  left : Fin rank → α → ℂ
  right : Fin rank → β → ℂ
  error : α → β → ℂ
  exact_decomposition : ∀ x y,
    W x y = (∑ j, left j x * right j y) + error x y

/-- The decomposition separates the finite-rank part from the exact error. -/
theorem bilinearPairing_decomposition
    (W : α → β → ℂ) (u : α → ℂ) (v : β → ℂ)
    (D : KernelDecomposition W) :
    bilinearPairing W u v =
      (∑ j : Fin D.rank,
        (∑ x, u x * D.left j x) * (∑ y, D.right j y * v y))
      + bilinearPairing D.error u v := by
  classical
  rw [show W = fun x y =>
      (∑ j : Fin D.rank, D.left j x * D.right j y) + D.error x y
    from funext fun x => funext fun y => D.exact_decomposition x y]
  simp [bilinearPairing, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]

end Erdos687Jacobs.Spine.PAP687
