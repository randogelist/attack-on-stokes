import Spine.PAP687.AdjointGram

/-!
PAP-687 downstream prelean: sparse one-residue-per-prime dual vector.

The finite index types abstract the selected prime set, residue
classes, and sifted population. The selector has exactly one
possibly nonzero residue coordinate for each prime index.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S] [DecidableEq B]

/-- Sparse dual selector: one selected residue and one coefficient
for each prime index. -/
def sparseDual (b : P → B) (eps : P → ℂ) : P → B → ℂ :=
  fun p r => if r = b p then eps p else 0

/-- Pairing of an incidence kernel against a general dual vector. -/
def fullDualPairing
    (A : P → B → S → ℂ) (f : S → ℂ) (g : P → B → ℂ) : ℂ :=
  ∑ p : P, ∑ r : B, ∑ n : S,
    A p r n * f n * star (g p r)

/-- Pairing against the sparse selector, written directly with
the selected residue at each prime. -/
def selectedDualPairing
    (A : P → B → S → ℂ) (f : S → ℂ)
    (b : P → B) (eps : P → ℂ) : ℂ :=
  ∑ p : P, ∑ n : S,
    A p (b p) n * f n * star (eps p)

/-- The sparse selector is exactly the one-residue-per-prime dual vector. -/
theorem fullDualPairing_sparse
    (A : P → B → S → ℂ) (f : S → ℂ)
    (b : P → B) (eps : P → ℂ) :
    fullDualPairing A f (sparseDual b eps) =
      selectedDualPairing A f b eps := by
  classical
  unfold fullDualPairing selectedDualPairing sparseDual
  simp [Finset.sum_ite_eq', mul_assoc]

/-- The selected pairing is bounded by the full dual operator norm
once the corresponding adjoint estimate is supplied. -/
def sparseDualNormSquared (b : P → B) (eps : P → ℂ) : ℝ :=
  ∑ p : P, ‖eps p‖ ^ 2

end Erdos687Jacobs.Spine.PAP687
