import OZDI_asym.Spine.Prime
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.Artinian.Module

/-!
# A common Dirichlet coefficient prefix on a finite space of tests

The polynomial family can have arbitrary complex coefficients. The prefix
is chosen before the linear combination. This qualitative result does not
give the prime bound or the norm estimate of the growing-pattern argument.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

variable {ι : Type*} [Fintype ι]

private def familyCoefficients (P : ι → Test) :
    (ι → ℂ) →ₗ[ℂ] ArithmeticFunction ℂ :=
  (MvPolynomial.aeval jetAF : Test →ₐ[ℂ] ArithmeticFunction ℂ).toLinearMap.comp
    (Fintype.linearCombination ℂ P)

private def prefixKernel (P : ι → Test) (K : ℕ) : Submodule ℂ (ι → ℂ) where
  carrier := {a | ∀ n < K, familyCoefficients P a (n + 1) = 0}
  zero_mem' := by
    intro n _
    rw [map_zero, ArithmeticFunction.zero_apply]
  add_mem' := by
    intro a b ha hb n hn
    rw [map_add (familyCoefficients P) a b, ArithmeticFunction.add_apply,
      ha n hn, hb n hn, add_zero]
  smul_mem' := by
    intro c a ha n hn
    rw [map_smul, ArithmeticFunction.smul_map, ha n hn, smul_zero]

/-- Every nonzero polynomial in a fixed finite span has a nonzero coefficient
among the same first K positive integers. -/
theorem exists_family_prefix (P : ι → Test) :
    ∃ K : ℕ, ∀ a : ι → ℂ, (∑ i, a i • P i) ≠ 0 →
      ∃ n < K, coefficients (∑ i, a i • P i) (n + 1) ≠ 0 := by
  obtain ⟨_, ⟨K, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range (prefixKernel P)) (Set.range_nonempty _)
  refine ⟨K, ?_⟩
  intro a ha
  by_contra hn
  have hmem : a ∈ prefixKernel P K := by
    intro n hlt
    change coefficients (∑ i, a i • P i) (n + 1) = 0
    exact not_ne_iff.mp (fun h => hn ⟨n, hlt, h⟩)
  obtain ⟨n, hne⟩ := exists_coefficient ha
  let M := max K (n + 1)
  have hle : prefixKernel P M ≤ prefixKernel P K := by
    intro x hx j hj
    exact hx j (hj.trans_le (le_max_left K (n + 1)))
  have heq : prefixKernel P M = prefixKernel P K := by
    by_contra hdiff
    exact hmin _ ⟨M, rfl⟩ (lt_of_le_of_ne hle hdiff)
  have hm : a ∈ prefixKernel P M := heq.symm ▸ hmem
  exact hne (hm n ((Nat.lt_succ_self n).trans_le (le_max_right K (n + 1))))

/-- For a linearly independent family the prefix detects every nonzero row. -/
theorem exists_uniform_prefix (P : ι → Test) (hP : LinearIndependent ℂ P) :
    ∃ K : ℕ, ∀ a : ι → ℂ, a ≠ 0 →
      ∃ n < K, coefficients (∑ i, a i • P i) (n + 1) ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_family_prefix P
  refine ⟨K, ?_⟩
  intro a ha
  apply hK a
  intro hz
  exact ha (funext ((Fintype.linearIndependent_iff.mp hP) a hz))

end Secondgen.Admission.OZDIAsym.DensityOne

end
