import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS.supplication_04.FinitePrefixFibers_uncompiled
import Mathlib.Data.Finsupp.Option
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! AX06 supplication 05: exact Option-index constant coordinate and
coefficient-field transport. Countability is not used. Prepared source only. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

def ax06ComplexCoefficients (K : Type*) [Field K] [Algebra K ℂ]
    (h : Option DirichletLIndex →₀ K) : DirichletLIndex →₀ ℂ :=
  Finsupp.mapRange (algebraMap K ℂ) (map_zero _) h.some

theorem ax06_option_linearCombination_eq {b : ℕ} {σ : ℝ}
    (K : Type*) [Field K] [Algebra K ℂ]
    (h : Option DirichletLIndex →₀ K) (c : FrontdoorCode b σ) :
    Finsupp.linearCombination K (dirichletLWithOne b σ c) h =
      algebraMap K ℂ (h none) +
        dirichletAffineValue b σ (ax06ComplexCoefficients K h) c := by
  classical
  have hinj : Function.Injective (algebraMap K ℂ) := (algebraMap K ℂ).injective
  have hsupport : (ax06ComplexCoefficients K h).support = h.some.support :=
    Finsupp.support_mapRange_of_injective (map_zero (algebraMap K ℂ)) h.some hinj
  rw [Finsupp.linearCombination_option]
  simp only [dirichletLWithOne, Function.comp_apply, Algebra.smul_def, mul_one,
    Finsupp.linearCombination_apply, dirichletAffineValue, Finsupp.sum, hsupport] <;>
    congr 1 <;>
    apply Finset.sum_congr rfl <;>
    intro i hi <;>
    simp only [ax06ComplexCoefficients, Finsupp.mapRange_apply, Algebra.smul_def]

theorem ax06_option_finite_fibers {b : ℕ} {σ : ℝ}
    (K : Type*) [Field K] [Algebra K ℂ]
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
    rw [ax06_option_linearCombination_eq K h c, hg] at hmem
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
    rw [ax06_option_linearCombination_eq K h c] at hmem
    change dirichletAffineValue b σ (ax06ComplexCoefficients K h) c =
      -(algebraMap K ℂ (h none))
    exact eq_neg_of_add_eq_zero_right hmem

end NumberTheory.FrontdoorSpecialisation2
