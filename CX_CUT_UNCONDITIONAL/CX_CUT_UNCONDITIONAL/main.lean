import CX_CUT_UNCONDITIONAL.Spine.Monic
import CX_CUT_UNCONDITIONAL.Spine.Difference

/-! Compact proof obligations equivalent to the supplied statement.
The final unconditional theorem name is reserved for a proof with no inputs. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

def CX_CUT_REDUCED : Prop :=
  AbsolutePrefix coreRows ∧
  AbsolutePrefix (UniversalRows ∅) ∧
  MonicBelow100 ∧
  SparseDifferenceTarget ∧
  MonicBoundTarget

theorem CX_CUT_UNCONDITIONAL_iff_reduced :
    CX_CUT_UNCONDITIONAL ↔ CX_CUT_REDUCED := by
  rw [frozen_iff_arithmetic]
  constructor
  · rintro ⟨⟨core, full⟩, monic, _, diff, allK⟩
    refine ⟨core, full ∅, ?_, difference_iff_sparse.mp diff, allK⟩
    intro xs hx k lo hi
    exact monic xs hx k lo (by omega)
  · rintro ⟨core, empty, small, sparse, allK⟩
    have monic := monic_from_small_and_E07 small allK
    exact ⟨⟨core, full_prefix_iff_empty.mpr empty⟩, monic,
      cubic_from_E03_E07 monic allK, difference_iff_sparse.mpr sparse, allK⟩

theorem CX_CUT_UNCONDITIONAL_of_reduced
    (proofs : CX_CUT_REDUCED) : CX_CUT_UNCONDITIONAL :=
  CX_CUT_UNCONDITIONAL_iff_reduced.mpr proofs

/-- Sufficient local estimates. This helper is distinct from the unconditional goal. -/
theorem CX_CUT_UNCONDITIONAL_of_estimates
    (core : AbsolutePrefix coreRows)
    (empty : AbsolutePrefix (UniversalRows ∅))
    (small : ∀ xs : List ℤ, xs ≠ [] → ∀ k : ℕ, 1 ≤ k → k < 100 →
      |moment (oneCut (filtered xs)) k| ≤
        386 * (xs.length : ℝ) * (7 / 6 : ℝ)^k)
    (localBound : Local41)
    (allK : MonicBoundTarget) : CX_CUT_UNCONDITIONAL :=
  CX_CUT_UNCONDITIONAL_of_reduced
    ⟨core, empty, monicBelow100_of_estimate small,
      difference_iff_sparse.mp (registry_difference_of_local41 localBound), allK⟩

end CutConstruction
end
