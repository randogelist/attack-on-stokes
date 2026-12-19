import OZDI_asym.main
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! Truncation for the actual shifted polynomial, using the core Dirichlet series. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

open Filter

/-- The first omitted integer is n + 2. The corresponding GP point has index n + 1. -/
theorem tail_bound (P : Test) (r n : ℕ) :
    ‖value P r - (∑ l ∈ Finset.range (n + 1),
      coefficients P (l + 1) * (point l : ℂ) ^ r)‖ ≤
      (∑' l : ℕ, ‖coefficients P (l + 1)‖) * point (n + 1) ^ r := by
  let f : ℕ → ℂ := fun l => coefficients P (l + 1) * (point l : ℂ) ^ r
  have hs : HasSum f (value P r) := moment_hasSum P r
  refine le_of_tendsto
    (hs.tendsto_sum_nat.sub_const (∑ l ∈ Finset.range (n + 1), f l)).norm ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with N hN
  change ‖(∑ l ∈ Finset.range N, f l) - (∑ l ∈ Finset.range (n + 1), f l)‖ ≤ _
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_subset_range.mpr hN)]
  let S := Finset.range N \ Finset.range (n + 1)
  calc
    ‖∑ l ∈ S, f l‖ ≤ ∑ l ∈ S, ‖f l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ S, ‖coefficients P (l + 1)‖ * point (n + 1) ^ r := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hle : n + 1 ≤ l := Nat.le_of_not_gt fun h =>
        (Finset.mem_sdiff.mp hl).2 (Finset.mem_range.mpr h)
      dsimp only [f]
      rw [norm_mul, norm_pow, Complex.norm_of_nonneg (point_mem l).1]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (point_mem l).1 (point_strictAnti.antitone hle) r) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((coefficients_summable P).sum_le_tsum S (fun _ _ => norm_nonneg _))
        (pow_nonneg (point_mem (n + 1)).1 r)

end Secondgen.Admission.OZDIAsym.DensityOne

end
