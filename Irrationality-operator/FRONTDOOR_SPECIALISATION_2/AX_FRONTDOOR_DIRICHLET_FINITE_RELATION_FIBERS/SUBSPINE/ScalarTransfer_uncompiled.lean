import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.FinitePrefix_uncompiled
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The finite-fiber receiver is derived, including the constant-only case.
SA03 asserts only the algebraic change-of-scalars identity. -/

noncomputable section
namespace NumberTheory.FrontdoorSpecialisation2

theorem ax06_subspine_option_fibers {b : ℕ} {σ : ℝ}
    (K : Type*) [Field K] [Algebra K ℂ]
    (sa03 : AX06_SA03_OPTION_SCALAR_IDENTITY K)
    (hAffine : DirichletAffineFiniteRelationFibers b σ) :
    DirichletFiniteRelationFibers b σ K := by
  classical
  intro h hh
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  by_cases hu : h.some = 0
  · have hc : h none ≠ 0 := by
      intro hz
      apply hh
      ext i
      cases i with
      | none => simpa using hz
      | some i =>
        have hi := congrArg (fun u : DirichletLIndex →₀ K => u i) hu
        simpa only [Finsupp.some_apply, Finsupp.zero_apply] using hi
    have he : algebraMap K ℂ (h none) ≠ 0 := by
      intro hz
      apply hc
      apply hinj
      simpa using hz
    have hg : ax06ComplexCoefficients K h = 0 := by
      simp [ax06ComplexCoefficients, hu]
    apply Set.Finite.subset Set.finite_empty
    intro c hmem
    change Finsupp.linearCombination K (dirichletLWithOne b σ c) h = 0 at hmem
    rw [sa03 b σ h c, hg] at hmem
    have heq : algebraMap K ℂ (h none) = 0 := by
      simpa [dirichletAffineValue] using hmem
    exact (he heq).elim
  · have hg : ax06ComplexCoefficients K h ≠ 0 := by
      intro hz
      apply hu
      exact (Finsupp.mapRange_eq_zero hinj (map_zero (algebraMap K ℂ))).1 hz
    apply (hAffine (ax06ComplexCoefficients K h) hg (-(algebraMap K ℂ (h none)))).subset
    intro c hmem
    change Finsupp.linearCombination K (dirichletLWithOne b σ c) h = 0 at hmem
    rw [sa03 b σ h c] at hmem
    change dirichletAffineValue b σ (ax06ComplexCoefficients K h) c =
      -(algebraMap K ℂ (h none))
    exact eq_neg_of_add_eq_zero_right hmem

end NumberTheory.FrontdoorSpecialisation2
