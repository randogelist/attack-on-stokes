import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_01.Dedekind_uncompiled
import FRONTDOOR_SPECIALISATION_2.AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE.supplication_02.CoefficientHom_uncompiled
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! AX01: finite relation readout. No dependency on AX03.
Initial uncompiled source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2

theorem ax01_concrete_independence
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION) :
    LinearIndependent ℂ dirichletCoefficient := by
  change LinearIndependent ℂ
    (fun i => (dirichletCoefficientHom h i : ℕ → ℂ))
  exact ax01_dedekind_independence ℕ DirichletLIndex ℂ
    (dirichletCoefficientHom h) (dirichletCoefficientHom_injective h)

theorem ax01_positive_relation_witness
    (h : AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION)
    (g : DirichletLIndex →₀ ℂ) (hg : g ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧
      g.sum (fun i z => z * dirichletCoefficient i n) ≠ 0 := by
  classical
  by_contra hnone
  have hz : ∀ n : ℕ,
      g.sum (fun i z => z * dirichletCoefficient i n) = 0 := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp [Finsupp.sum, h.zero]
    · by_contra hne
      exact hnone ⟨n, Nat.pos_of_ne_zero hn, hne⟩
  apply hg
  apply (linearIndependent_iff.mp (ax01_concrete_independence h)) g
  funext n
  rw [Finsupp.linearCombination_apply]
  simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] using hz n

end NumberTheory.FrontdoorSpecialisation2
