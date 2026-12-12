import KTheta6N.Spine.HighComplementMinor

/-!
# Exact one-pole determinant group

This candidate identifies the singleton-pole fiber for a matrix with exactly
one available pole.  It applies the externally audited grouped determinant
and empty-fiber identities, without assuming a mixed-minor identity.  The
general arbitrary-pole complementary-minor identity remains open.
-/

open Finset Polynomial
open scoped BigOperators

namespace KTheta.HighSingletonMinor
noncomputable section

/-- The power set of one label has precisely the empty and singleton
subsets. -/
theorem powerset_singleton_exact (a : ℕ) :
    ({a} : Finset ℕ).powerset = {∅, {a}} := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hT
    by_cases ha : a ∈ T
    · right
      ext x
      constructor
      · intro hx
        exact hT hx
      · intro hx
        have hx' : x = a := Finset.mem_singleton.mp hx
        subst x
        exact ha
    · left
      ext x
      constructor
      · intro hx
        have hx' : x = a := Finset.mem_singleton.mp (hT hx)
        subst x
        exact (ha hx).elim
      · intro hx
        exact (Finset.notMem_empty x hx).elim
  · rintro (rfl | rfl)
    · exact Finset.empty_subset _
    · intro x hx
      exact hx

/-- With a single available pole, its whole selected-label group is exactly
the determinant increment over the arbitrary background.  This is an exact
group identity, with no coefficientwise valuation hypothesis. -/
theorem singleton_group_eq_determinant_increment (m : ℕ)
    (B : Matrix (Fin m) (Fin m) ℚ[X]) (a : ℕ)
    (w : ℕ → ℚ[X]) (u v : ℕ → Fin m → ℚ[X]) :
    (∑ f ∈ HighPoleGrouping.poleChoices m {a} {a},
        (DetRankExpansion.chosenMatrix m B w u v f).det) =
      (DetRankExpansion.sumMatrix m B {a} w u v).det - B.det := by
  classical
  have h := HighPoleGrouping.determinant_grouped m B ({a} : Finset ℕ) w u v
  rw [powerset_singleton_exact] at h
  rw [Finset.sum_insert (by simp), Finset.sum_singleton] at h
  rw [HighComplementMinor.empty_group_eq_background_det] at h
  rw [h]
  ring

/-- Specialization of the exact single-pole identity to the frozen pencil.
The residual is the actual pencil with that pole term subtracted. -/
theorem actual_singleton_group_eq_delta_sub_residual (n a : ℕ) :
    (∑ f ∈ HighPoleGrouping.poleChoices (6*n) {a} {a},
        (DetRankExpansion.chosenMatrix (6*n)
          (DetRankExpansion.actualResidual n {a}) (HighRankOne.poleWeight n)
          (fun b i => HighRankOne.poleVector b i)
          (fun b i => HighRankOne.poleVector b i) f).det) =
      Family.delta n - (DetRankExpansion.actualResidual n {a}).det := by
  have h := singleton_group_eq_determinant_increment (6*n)
    (DetRankExpansion.actualResidual n {a}) a (HighRankOne.poleWeight n)
    (fun b i => HighRankOne.poleVector b i)
    (fun b i => HighRankOne.poleVector b i)
  rw [DetRankExpansion.actual_sumMatrix_eq_pencil] at h
  exact h

end
end KTheta.HighSingletonMinor
