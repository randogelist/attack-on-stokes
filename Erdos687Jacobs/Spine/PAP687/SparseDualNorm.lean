import Spine.PAP687.SparseDual

/-!
PAP-687 prelean: exact norm of the one-selected-residue-per-prime
dual vector. This is the normalization needed when the sparse
selector is fed into the adjoint operator bound.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B : Type*}
variable [Fintype P] [Fintype B] [DecidableEq B]

/-- Squared counting norm of a sparse dual selector. -/
def sparseDualCountingNormSquared
    (b : P → B) (eps : P → ℂ) : ℝ :=
  ∑ p : P, ∑ r : B, ‖sparseDual b eps p r‖ ^ 2

/-- Each prime contributes exactly the square of its selected
coefficient to the residue-coordinate norm. -/
theorem sparseDualCountingNormSquared_eq
    (b : P → B) (eps : P → ℂ) :
    sparseDualCountingNormSquared b eps =
      ∑ p : P, ‖eps p‖ ^ 2 := by
  classical
  unfold sparseDualCountingNormSquared sparseDual
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]

/-- Unit-modulus signs give one unit of dual mass per prime. -/
theorem sparseDualCountingNormSquared_of_unit
    (b : P → B) (eps : P → ℂ)
    (heps : ∀ p, ‖eps p‖ = 1) :
    sparseDualCountingNormSquared b eps = Fintype.card P := by
  rw [sparseDualCountingNormSquared_eq]
  simp [heps]

end Erdos687Jacobs.Spine.PAP687
