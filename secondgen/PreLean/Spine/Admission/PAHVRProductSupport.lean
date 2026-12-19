import PreLean.Spine.Admission.PAHVRProduct
import PreLean.Spine.Admission.PAHVRDisk

/-!
# Multiplication on the actual polynomial supports

The variables of a product can differ from either factor's variables.
Use a common finite chart for the product rule, then discard unused
coordinates separately on each side.
-/

namespace Secondgen.Admission
open Secondgen.Foundations

theorem PFunctional_mul_vars (A p : Poly) (hp : Relation p) (h : Index → ℂ) :
    PFunctional (A * p).vars (A * p) h = evalP A * PFunctional p.vars p h := by
  let I := (A * p).vars ∪ p.vars
  have h₁ : (A * p).vars ⊆ I := Finset.subset_union_left
  have h₂ : p.vars ⊆ I := Finset.subset_union_right
  rw [← PFunctional_eq_vars I (A * p) h₁, ← PFunctional_eq_vars I p h₂]
  exact PFunctional_mul_of_relation I A p hp h

theorem beta_mul_vars (A p : Poly) (hp : Relation p) (n : ℕ) :
    beta (A * p).vars (A * p) n = evalP A * beta p.vars p n :=
  PFunctional_mul_vars A p hp (fun i => ((GP.weight n * GP.feature i.1 i.2 n : ℝ) : ℂ))

theorem mangoldtBeta_mul_vars (A p : Poly) (hp : Relation p) (n : ℕ) :
    mangoldtBeta (A * p).vars (A * p) n = evalP A * mangoldtBeta p.vars p n := by
  rw [mangoldtBeta, mangoldtBeta, beta_mul_vars A p hp, mul_left_comm]

theorem pTransform_mul_vars (A p : Poly) (hp : Relation p) (z : ℂ) (hz : ‖z‖ < 1) :
    A6.atomicTransform (pAtoms (A * p).vars (A * p)) z =
      evalP A * A6.atomicTransform (pAtoms p.vars p) z := by
  rw [pTransform_eq_pairing _ _ _ hz, pTransform_eq_pairing _ _ _ hz]
  exact PFunctional_mul_vars A p hp _

theorem ahvrSpectralResponse_mul_vars (A p : Poly) (hp : Relation p) (s : ℝ) :
    ahvrSpectralResponse (A * p).vars (A * p) s =
      evalP A * ahvrSpectralResponse p.vars p s := by
  simp only [ahvrSpectralResponse, PFunctional_mul_vars A p hp, mul_sub]

theorem ahvrBinomial_mul_vars (A p : Poly) (hp : Relation p) (N : ℕ) :
    ahvrBinomial (A * p).vars (A * p) N = evalP A * ahvrBinomial p.vars p N := by
  simp only [ahvrBinomial, ahvrResponseSeq, ahvrSpectralResponse_mul_vars A p hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A nonzero multiplier preserves which prime powers survive, including
the first one. -/
theorem mangoldtBeta_mul_vars_zero_iff (A p : Poly) (hA : evalP A ≠ 0) (hp : Relation p)
    (n : ℕ) :
    mangoldtBeta (A * p).vars (A * p) n = 0 ↔ mangoldtBeta p.vars p n = 0 := by
  rw [mangoldtBeta_mul_vars A p hp, mul_eq_zero, or_iff_right hA]

end Secondgen.Admission
