import OZDI_asym.ZETA_FRONTIER.Spine.Ray
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# From a polynomial in the argument to polynomial coefficients

Both sides of the comparison evaluate the same polynomial in one extra
variable. On the left this variable belongs to the coefficient ring.
On the right it is the outer variable used in the odd-ray argument.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.ZetaFrontier

def polyMap : Polynomial ℂ →+* RightGerm :=
  toGerm.comp (RingHom.pi (f := fun _ : ℂ => ℂ) fun s => Polynomial.evalRingHom s)

scoped instance polynomialAlgebra : Algebra (Polynomial ℂ) RightGerm :=
  polyMap.toAlgebra

theorem polyMap_X : polyMap Polynomial.X = toGerm (fun s => s) := by
  change toGerm (fun s => Polynomial.eval s Polynomial.X) = _
  apply congrArg toGerm
  funext s
  exact Polynomial.eval_X

private theorem compare_eval (P : MvPolynomial (Option Index) ℂ) :
    MvPolynomial.eval₂Hom polyMap jets (MvPolynomial.optionEquivRight ℂ Index P) =
      outerEval (MvPolynomial.optionEquivLeft ℂ Index P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.optionEquivRight_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.optionEquivLeft_C]
    change toGerm (fun s => Polynomial.eval s (Polynomial.C c)) =
      toGerm (fun s => atPoint s (Polynomial.C (MvPolynomial.C c)))
    apply congrArg toGerm
    funext s
    rw [Polynomial.eval_C]
    change c = Polynomial.eval₂ (MvPolynomial.aeval (values s) : Test →ₐ[ℂ] ℂ).toRingHom
      s (Polynomial.C (MvPolynomial.C c))
    rw [Polynomial.eval₂_C]
    change c = MvPolynomial.aeval (values s) (MvPolynomial.C c : Test)
    simp
  | add P Q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, hp]
    refine congrArg (fun z : RightGerm => outerEval (MvPolynomial.optionEquivLeft ℂ Index P) * z) ?_
    cases i with
    | none =>
      rw [MvPolynomial.optionEquivRight_X_none, MvPolynomial.eval₂Hom_C,
        polyMap_X, MvPolynomial.optionEquivLeft_X_none]
      change toGerm (fun s => s) = toGerm (fun s => atPoint s Polynomial.X)
      apply congrArg toGerm
      funext s
      exact (Polynomial.eval₂_X (MvPolynomial.aeval (values s) : Test →ₐ[ℂ] ℂ).toRingHom s).symm
    | some i =>
      rw [MvPolynomial.optionEquivRight_X_some, MvPolynomial.eval₂Hom_X',
        MvPolynomial.optionEquivLeft_X_some]
      change toGerm (fun s => values s i) =
        toGerm (fun s => atPoint s (Polynomial.C (MvPolynomial.X i)))
      apply congrArg toGerm
      funext s
      change values s i = Polynomial.eval₂ (MvPolynomial.aeval (values s) : Test →ₐ[ℂ] ℂ).toRingHom
        s (Polynomial.C (MvPolynomial.X i))
      rw [Polynomial.eval₂_C]
      change values s i = MvPolynomial.aeval (values s) (MvPolynomial.X i : Test)
      rw [MvPolynomial.aeval_X]

theorem polynomial_independent : AlgebraicIndependent (Polynomial ℂ) jets := by
  apply algebraicIndependent_iff.mpr
  intro P he
  obtain ⟨Q, rfl⟩ := (MvPolynomial.optionEquivRight ℂ Index).surjective P
  change MvPolynomial.eval₂Hom polyMap jets (MvPolynomial.optionEquivRight ℂ Index Q) = 0 at he
  rw [compare_eval] at he
  have hQ : Q = 0 := by
    apply (MvPolynomial.optionEquivLeft ℂ Index).injective
    rw [map_zero]
    by_contra hn
    exact outerEval_ne hn he
  rw [hQ, map_zero]

end Secondgen.Admission.OZDIAsym.ZetaFrontier

end
