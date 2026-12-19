import PreLean.Spine.Admission.PLinks
import PreLean.Spine.Admission.PAHVRBinomial

/-!
# Multiplying a relation by an arbitrary polynomial

On a common finite chart the second term of the product rule vanishes
when `p` is a relation. Each linear measurement of its gradient therefore
scales by the same factor `evalP A`.
-/

namespace Secondgen.Admission

open Secondgen.Foundations

theorem gradient_mul (A p : Poly) (i : Index) :
    gradient (A * p) i = evalP A * gradient p i + evalP p * gradient A i := by
  simp only [gradient, MvPolynomial.pderiv_mul, map_add, map_mul]
  rw [add_comm, mul_comm _ (evalP p)]

theorem gradient_mul_of_relation (A p : Poly) (hp : Relation p) (i : Index) :
    gradient (A * p) i = evalP A * gradient p i := by
  rw [gradient_mul, (relation_iff_eval_eq_zero p).mp hp, zero_mul, add_zero]

theorem PFunctional_mul (I : Finset Index) (A p : Poly) (h : Index → ℂ) :
    PFunctional I (A * p) h =
      evalP A * PFunctional I p h + evalP p * PFunctional I A h := by
  simp only [PFunctional, gradient_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem PFunctional_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (h : Index → ℂ) :
    PFunctional I (A * p) h = evalP A * PFunctional I p h := by
  rw [PFunctional_mul, (relation_iff_eval_eq_zero p).mp hp, zero_mul, add_zero]

/-- Enlarging the chart beyond the variables of a polynomial adds only zero terms. -/
theorem PFunctional_eq_vars (I : Finset Index) (p : Poly) (hI : p.vars ⊆ I)
    (h : Index → ℂ) : PFunctional I p h = PFunctional p.vars p h := by
  unfold PFunctional
  symm
  apply Finset.sum_subset hI
  intro i _ hi
  rw [gradient, MvPolynomial.pderiv_eq_zero_of_notMem_vars hi, map_zero, zero_mul]

theorem beta_mul_of_relation (I : Finset Index) (A p : Poly) (hp : Relation p) (n : ℕ) :
    beta I (A * p) n = evalP A * beta I p n := by
  simp only [beta, gradient_mul_of_relation A p hp, Finset.mul_sum, mul_assoc]

theorem mangoldtBeta_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (n : ℕ) :
    mangoldtBeta I (A * p) n = evalP A * mangoldtBeta I p n := by
  unfold mangoldtBeta
  rw [beta_mul_of_relation I A p hp, mul_left_comm]

theorem pTransform_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (z : ℂ) (hz : ‖z‖ < 1) :
    A6.atomicTransform (pAtoms I (A * p)) z =
      evalP A * A6.atomicTransform (pAtoms I p) z := by
  rw [pTransform_eq_pairing I (A * p) z hz, pTransform_eq_pairing I p z hz]
  exact PFunctional_mul_of_relation I A p hp (pTransformJet z)

theorem ahvrSpectralResponse_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (s : ℝ) :
    ahvrSpectralResponse I (A * p) s = evalP A * ahvrSpectralResponse I p s := by
  simp only [ahvrSpectralResponse, PFunctional_mul_of_relation I A p hp, mul_sub]

theorem ahvrResponseSeq_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (r : ℕ) :
    ahvrResponseSeq I (A * p) r = evalP A * ahvrResponseSeq I p r :=
  ahvrSpectralResponse_mul_of_relation I A p hp (ahvrSampleShift r)

theorem ahvrBinomial_mul_of_relation (I : Finset Index) (A p : Poly)
    (hp : Relation p) (N : ℕ) :
    ahvrBinomial I (A * p) N = evalP A * ahvrBinomial I p N := by
  unfold ahvrBinomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [ahvrResponseSeq_mul_of_relation I A p hp, mul_left_comm]

end Secondgen.Admission
