import Spine.PAP687.SparseAdjointOperator
import Spine.PAP687.RoughGramOperator

/-!
PAP-687 prelean: explicit sparse-selector normalization and
the corrected D177 strict threshold receiver.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S]

/-- Squared norm of the one-residue-per-prime selector. -/
def selectorEnergy (eps : P → ℂ) : ℝ :=
  ∑ p : P, ‖eps p‖ ^ 2

/-- Unit-modulus selectors have energy equal to the number of primes. -/
theorem selectorEnergy_unit
    (eps : P → ℂ) (heps : ∀ p, ‖eps p‖ = 1) :
    selectorEnergy eps = Fintype.card P := by
  unfold selectorEnergy
  simp [heps]

/-- Correct D177 strict threshold, with N and H explicit. -/
def PAPStrictThreshold (N H : ℝ) : ℝ :=
  (1 - H) * Real.sqrt N

/-- A supplied uniform adjoint estimate is exactly the threshold
needed by the frozen PAP survivor argument. -/
structure SparseAdjointThresholdCertificate
    (N H : ℝ) (adjointNorm : ℝ) where
  N_nonneg : 0 ≤ N
  H_lt_one : H < 1
  norm_nonneg : 0 ≤ adjointNorm
  strict_bound : adjointNorm < PAPStrictThreshold N H

theorem sparseAdjoint_threshold
    (N H adjointNorm : ℝ)
    (C : SparseAdjointThresholdCertificate N H adjointNorm) :
    adjointNorm < (1 - H) * Real.sqrt N :=
  C.strict_bound

end Erdos687Jacobs.Spine.PAP687
