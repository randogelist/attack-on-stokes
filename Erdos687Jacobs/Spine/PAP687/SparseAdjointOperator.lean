import Spine.PAP687.SparseDual

/-!
PAP-687 prelean: exact adjoint action on the one-residue-per-prime
sparse dual vector.

This is the finite operator identity underlying D177 and D180.
The arithmetic incidence entries are supplied by the Ramanujan
adapter; no analytic norm estimate is asserted.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S]
variable [DecidableEq B]

/-- Adjoint action of a finite incidence kernel on a general dual vector. -/
def finiteAdjointAction
    (A : S → P → B → ℂ) (g : P → B → ℂ) (n : S) : ℂ :=
  ∑ p : P, ∑ r : B, A n p r * star (g p r)

/-- Adjoint action after selecting one residue and one coefficient
for each prime index. -/
def sparseAdjointAction
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ)
    (n : S) : ℂ :=
  ∑ p : P, A n p (b p) * star (eps p)

/-- The general adjoint action on the sparse selector is exactly
the one-residue-per-prime sum. -/
theorem finiteAdjointAction_sparse
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ)
    (n : S) :
    finiteAdjointAction A (sparseDual b eps) n =
      sparseAdjointAction A b eps n := by
  classical
  unfold finiteAdjointAction sparseAdjointAction sparseDual
  simp [Finset.sum_ite_eq', mul_assoc]

/-- The finite adjoint vector on the sparse selector. -/
def sparseAdjointVector
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ) : S → ℂ :=
  fun n => sparseAdjointAction A b eps n

/-- Exact selected-coordinate formula for the sparse adjoint vector. -/
theorem sparseAdjointVector_eq
    (A : S → P → B → ℂ) (b : P → B) (eps : P → ℂ) :
    sparseAdjointVector A b eps =
      fun n => ∑ p : P, A n p (b p) * star (eps p) := by
  funext n
  rfl

end Erdos687Jacobs.Spine.PAP687
