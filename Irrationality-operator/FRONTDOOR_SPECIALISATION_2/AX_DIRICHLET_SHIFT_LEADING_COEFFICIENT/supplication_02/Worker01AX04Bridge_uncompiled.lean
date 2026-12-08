import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.subspine.SubAxioms_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SubAxioms_uncompiled
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Lean.Elab.Tactic.Omega

/-! Cross-package support: reuse the exact AX04 inner-series estimates
to construct AX03 SUBAX02 and SUBAX03.

Only the frozen contracts are imported. In particular neither the AX03
nor the AX04 native proof provider is required here. The original
coefficient family, shift convention and relationBound are unchanged. -/

noncomputable section

open scoped BigOperators LSeries.notation

namespace NumberTheory.FrontdoorSpecialisation2

/-- Identify the actual L-series term with the weighted coefficient
divided by the natural shift power, including the totalized zero term. -/
theorem ax03_worker01_shift_term_identity
    (i : DirichletLIndex) (r n : ℕ) :
    LSeries.term (↗(i.primitive.character))
        ((2 * i.weight + 1 + 2 * r : ℕ) : ℂ) n =
      dirichletCoefficient i n / (n : ℂ) ^ (2 * r) := by
  by_cases hn : n = 0
  · subst n
    have hp : 2 * i.weight + 1 ≠ 0 := by omega
    simp [dirichletCoefficient, zero_pow hp]
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_natCast, pow_add,
      dirichletCoefficient, div_div]

theorem ax03_worker01_coefficient_comparison
    (hInner : AX04_InnerComparison) (i : DirichletLIndex) (n : ℕ) :
    ‖dirichletCoefficient i n‖ ≤ 1 / (n : ℝ) ^ 3 := by
  simpa only [ax03_worker01_shift_term_identity, Nat.mul_zero,
    pow_zero, div_one] using hInner i 0 n

/-- AX03 SUBAX02 is supplied by the two shared AX04 estimates. -/
theorem ax03_worker01_sub02_from_ax04
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison) :
    AX03_SUBAX_02 := by
  intro g
  classical
  constructor
  · have hC : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 3) dirichletLBound := hCubic
    unfold relationBound
    rw [mul_comm dirichletLBound]
    exact hC.mul_left (g.sum (fun _ z => ‖z‖))
  · intro n
    unfold relationCoefficient Finsupp.sum
    calc
      ‖∑ i ∈ g.support, g i * dirichletCoefficient i n‖ ≤
          ∑ i ∈ g.support, ‖g i * dirichletCoefficient i n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ g.support, ‖g i‖ * (1 / (n : ℝ) ^ 3) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (ax03_worker01_coefficient_comparison hInner i n) (norm_nonneg _)
      _ = _ := by rw [Finset.sum_mul]

theorem ax03_worker01_value_hasSum_from_ax04
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison)
    (i : DirichletLIndex) (r : ℕ) :
    HasSum (fun n : ℕ => dirichletCoefficient i n / (n : ℂ) ^ (2 * r))
      (dirichletLValue i r) := by
  have hC : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 3) dirichletLBound := hCubic
  have hs : Summable
      (fun n : ℕ => dirichletCoefficient i n / (n : ℂ) ^ (2 * r)) := by
    refine hC.summable.of_norm_bounded ?_
    intro n
    rw [← ax03_worker01_shift_term_identity i r n]
    exact hInner i r n
  have heq : (∑' n : ℕ, dirichletCoefficient i n / (n : ℂ) ^ (2 * r)) =
      dirichletLValue i r := by
    unfold dirichletLValue LSeries
    exact tsum_congr (fun n => (ax03_worker01_shift_term_identity i r n).symm)
  simpa only [heq] using hs.hasSum

/-- AX03 SUBAX03 is supplied by the same two estimates and finite
linear-combination transport. No additional analytic input is needed. -/
theorem ax03_worker01_sub03_from_ax04
    (hCubic : AX04_CubicMajorant) (hInner : AX04_InnerComparison) :
    AX03_SUBAX_03 := by
  intro g r
  classical
  have h : HasSum
      (fun n : ℕ => ∑ i ∈ g.support,
        g i * (dirichletCoefficient i n / (n : ℂ) ^ (2 * r)))
      (∑ i ∈ g.support, g i * dirichletLValue i r) :=
    hasSum_sum (s := g.support) (fun i hi =>
      (ax03_worker01_value_hasSum_from_ax04 hCubic hInner i r).mul_left (g i))
  change HasSum _ (∑ i ∈ g.support, g i * dirichletLValue i r)
  refine h.congr_fun ?_
  intro n
  simp only [relationCoefficient, Finsupp.sum, div_eq_mul_inv, Finset.sum_mul,
    mul_assoc]

end NumberTheory.FrontdoorSpecialisation2
