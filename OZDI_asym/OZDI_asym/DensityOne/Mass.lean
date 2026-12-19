import OZDI_asym.DensityOne.Tests
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Absolute coefficient mass of a finite linear combination of jet tests. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

/-- Bound the Dirichlet coefficient mass by the row height times the total
mass of its basis. Only finite sums are interchanged before taking the limit. -/
theorem row_mass_bound {cols : Finset ℕ} {basis : ℕ → Test} {P : Test}
    {a : ℕ → ℂ} {H M : ℝ} (hh : 0 ≤ H)
    (hrep : ∀ l : ℕ, coefficients P (l + 1) =
      ∑ j ∈ cols, a j * coefficients (basis j) (l + 1))
    (ha : ∀ j ∈ cols, ‖a j‖ ≤ H)
    (hm : (∑ j ∈ cols, ∑' l : ℕ, ‖coefficients (basis j) (l + 1)‖) ≤ M) :
    (∑' l : ℕ, ‖coefficients P (l + 1)‖) ≤ H * M := by
  refine le_of_tendsto' (coefficients_summable P).hasSum.tendsto_sum_nat ?_
  intro n
  calc
    (∑ l ∈ Finset.range n, ‖coefficients P (l + 1)‖) ≤
        ∑ l ∈ Finset.range n, ∑ j ∈ cols, H * ‖coefficients (basis j) (l + 1)‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hrep l]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ha j hj) (norm_nonneg _)
    _ = H * (∑ j ∈ cols, ∑ l ∈ Finset.range n, ‖coefficients (basis j) (l + 1)‖) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    _ ≤ H * M := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hm) hh
      refine Finset.sum_le_sum fun j _ => ?_
      exact (coefficients_summable (basis j)).sum_le_tsum (Finset.range n)
        (fun _ _ => norm_nonneg _)

end Secondgen.Admission.OZDIAsym.DensityOne

end
