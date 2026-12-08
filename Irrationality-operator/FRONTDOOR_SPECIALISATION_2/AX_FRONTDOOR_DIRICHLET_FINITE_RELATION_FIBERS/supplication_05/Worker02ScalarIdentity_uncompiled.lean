import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.SUBSPINE.SubAxioms_uncompiled
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Independent AX06 SA03 donor. No AX03, AX04, AX05 or analytic
AX06 proof candidate is imported. Native work-check pending. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- The Option-indexed linear combination is exactly the constant
coordinate plus the complex affine combination. -/
theorem ax06_worker02_option_identity (K : Type*) [Field K] [Algebra K ℂ]
    (b : ℕ) (σ : ℝ) (h : Option DirichletLIndex →₀ K)
    (c : FrontdoorCode b σ) :
    Finsupp.linearCombination K (dirichletLWithOne b σ c) h =
      algebraMap K ℂ (h none) +
        dirichletAffineValue b σ (ax06ComplexCoefficients K h) c := by
  classical
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hsupport : (ax06ComplexCoefficients K h).support = h.some.support :=
    Finsupp.support_mapRange_of_injective (map_zero (algebraMap K ℂ)) h.some hinj
  have hsum : Finsupp.linearCombination K (fun i : DirichletLIndex =>
      dirichletLSeries b σ c i) h.some =
      dirichletAffineValue b σ (ax06ComplexCoefficients K h) c := by
    rw [Finsupp.linearCombination_apply]
    unfold dirichletAffineValue Finsupp.sum
    rw [hsupport]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Algebra.smul_def, ax06ComplexCoefficients, Finsupp.mapRange_apply]
  rw [Finsupp.linearCombination_option]
  change h none • (1 : ℂ) +
      Finsupp.linearCombination K (fun i : DirichletLIndex =>
        dirichletLSeries b σ c i) h.some = _
  rw [hsum, Algebra.smul_def, mul_one]

/-- Supply precisely AX06's frozen third sub-axiom, with no analytic premises. -/
theorem ax06_worker02_sa03_native (K : Type*) [Field K] [Algebra K ℂ] :
    AX06_SA03_OPTION_SCALAR_IDENTITY K := by
  intro b σ h c
  exact ax06_worker02_option_identity K b σ h c

end NumberTheory.FrontdoorSpecialisation2
