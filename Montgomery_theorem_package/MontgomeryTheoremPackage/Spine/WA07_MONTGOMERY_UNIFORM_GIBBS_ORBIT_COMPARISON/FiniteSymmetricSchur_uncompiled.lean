import MontgomeryTheoremPackage.Spine.Core

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Elementary inequality 2ab <= a^2+b^2. -/
theorem mul_le_average_sq (a b : ℝ) :
    a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a - b)]

/--
Finite symmetric Schur quadratic inequality.

For a nonnegative symmetric kernel K, the quadratic form is bounded by the
coefficient-square weighted row mass. No normed-space machinery is needed.
-/
theorem finite_symmetric_kernel_quadratic_le
    {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (K : ι → ι → ℝ)
    (hK0 : ∀ i j, 0 ≤ K i j)
    (hKsym : ∀ i j, K i j = K j i) :
    (∑ i : ι, ∑ j : ι, b i * b j * K i j) ≤
      ∑ i : ι, (b i) ^ 2 * ∑ j : ι, K i j := by
  have hpoint :
      ∀ i j : ι,
        b i * b j * K i j ≤
          ((b i) ^ 2 + (b j) ^ 2) / 2 * K i j := by
    intro i j
    exact mul_le_mul_of_nonneg_right (mul_le_average_sq (b i) (b j))
      (hK0 i j)
  have hsum :
      (∑ i : ι, ∑ j : ι, b i * b j * K i j) ≤
        ∑ i : ι, ∑ j : ι,
          ((b i) ^ 2 + (b j) ^ 2) / 2 * K i j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hpoint i j
  have hcol :
      (∑ j : ι, (b j) ^ 2 * ∑ i : ι, K i j) =
        ∑ j : ι, (b j) ^ 2 * ∑ i : ι, K j i := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact hKsym i j
  calc
    (∑ i : ι, ∑ j : ι, b i * b j * K i j)
      ≤ ∑ i : ι, ∑ j : ι,
          ((b i) ^ 2 + (b j) ^ 2) / 2 * K i j := hsum
    _ =
      (1 / 2 : ℝ) *
          (∑ i : ι, (b i) ^ 2 * ∑ j : ι, K i j) +
        (1 / 2 : ℝ) *
          (∑ j : ι, (b j) ^ 2 * ∑ i : ι, K i j) := by
            simp_rw [add_mul, div_eq_mul_inv, Finset.sum_add_distrib,
              Finset.mul_sum, Finset.sum_mul]
            ring
    _ =
      (1 / 2 : ℝ) *
          (∑ i : ι, (b i) ^ 2 * ∑ j : ι, K i j) +
        (1 / 2 : ℝ) *
          (∑ j : ι, (b j) ^ 2 * ∑ i : ι, K j i) := by
            rw [hcol]
    _ = ∑ i : ι, (b i) ^ 2 * ∑ j : ι, K i j := by ring

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
