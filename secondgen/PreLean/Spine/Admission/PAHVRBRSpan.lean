import PreLean.Spine.Admission.PFunctional
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Secondgen.Admission

open MvPolynomial

/-- Evaluations of bounded total degree on a fixed finite set of jets lie in
a finite-dimensional rational subspace. Bounding each variable separately
gives a suitable space even when the allowed support is empty. -/
theorem exists_jet_polynomial_span (I : Finset Index) (d : ℕ) :
    ∃ W : Submodule ℚ ℂ, FiniteDimensional ℚ W ∧
      ∀ q : Poly, q.vars ⊆ I → q.totalDegree ≤ d → evalP q ∈ W := by
  let f : ↥I → Index := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  let L : MvPolynomial (↥I) ℚ →ₗ[ℚ] ℂ := (evalP.comp (rename f)).toLinearMap
  refine ⟨(restrictDegree (↥I) ℚ d).map L, by infer_instance, ?_⟩
  intro q hq hd
  have hs : (q.vars : Set Index) ⊆ Set.range f := by
    intro i hi
    exact ⟨⟨i, hq hi⟩, rfl⟩
  obtain ⟨p, hp⟩ := exists_rename_eq_of_vars_subset_range q f hf hs
  refine Submodule.mem_map.mpr ⟨p, ?_, ?_⟩
  · apply (mem_restrictDegree _ p d).mpr
    intro m hm i
    have hi : degreeOf i p ≤ d := by
      rw [← degreeOf_rename_of_injective hf i, hp]
      exact (degreeOf_le_totalDegree q (f i)).trans hd
    exact degreeOf_le_iff.mp hi m hm
  · exact congrArg evalP hp

end Secondgen.Admission
