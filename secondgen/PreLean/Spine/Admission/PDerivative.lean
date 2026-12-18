import PreLean.Spine.Admission.PFunctional
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The P-functional as the directional derivative of polynomial evaluation

The base point is the odd-zeta jet family. The direction is arbitrary and
the polynomial need not vanish at the base point.
-/

namespace Secondgen.Admission

open MvPolynomial

private theorem pFunctional_mul (I : Finset Index) (p q : Poly) (h : Index → ℂ) :
    PFunctional I (p * q) h =
      PFunctional I p h * evalP q + evalP p * PFunctional I q h := by
  unfold PFunctional
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [gradient, pderiv_mul, map_add, map_mul]
  ring

/-- Track a sufficient finite set through induction, allowing cancellation
of variables when two polynomials are added. -/
private theorem hasDerivAt_on_supersets (p : Poly) (h : Index → ℂ) :
    ∃ J : Finset Index, ∀ I : Finset Index, J ⊆ I →
      HasDerivAt (fun t : ℂ => aeval (fun i => zetaJet i + t * h i) p)
        (PFunctional I p h) 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨∅, fun I _ => ?_⟩
    simp only [aeval_C, PFunctional, gradient, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    obtain ⟨J, hJ⟩ := hp
    obtain ⟨K, hK⟩ := hq
    refine ⟨J ∪ K, fun I hI => ?_⟩
    obtain ⟨hj, hk⟩ := Finset.union_subset_iff.mp hI
    simp only [PFunctional, gradient, map_add, add_mul, Finset.sum_add_distrib]
    exact (hJ I hj).add (hK I hk)
  | mul_X p j hp =>
    obtain ⟨J, hJ⟩ := hp
    refine ⟨insert j J, fun I hI => ?_⟩
    obtain ⟨hj, hsub⟩ := Finset.insert_subset_iff.mp hI
    have hX : PFunctional I (X j) h = h j := by
      unfold PFunctional gradient
      rw [Finset.sum_eq_single_of_mem j hj]
      · rw [pderiv_X_self, map_one, one_mul]
      · intro i _ hne
        rw [pderiv_X_of_ne hne.symm, map_zero, zero_mul]
    have hd := (hasDerivAt_mul_const (x := (0 : ℂ)) (h j)).const_add (zetaJet j)
    rw [pFunctional_mul, hX]
    simp only [map_mul, evalP, aeval_X]
    simpa only [zero_mul, add_zero] using (hJ I hsub).fun_mul hd

theorem pFunctional_hasDerivAt {I : Finset Index} {p : Poly}
    (hp : SupportedOn I p) (h : Index → ℂ) :
    HasDerivAt (fun t : ℂ => MvPolynomial.aeval (fun i => zetaJet i + t * h i) p)
      (PFunctional I p h) 0 := by
  obtain ⟨J, hJ⟩ := hasDerivAt_on_supersets p h
  have he : PFunctional I p h = PFunctional (I ∪ J) p h := by
    unfold PFunctional
    apply Finset.sum_subset Finset.subset_union_left
    intro i _ hi
    rw [gradient, hp i hi, map_zero, zero_mul]
  rw [he]
  exact hJ _ Finset.subset_union_right

end Secondgen.Admission
