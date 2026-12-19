import OZDI_asym.Density
import OZDI_asym.ZETA_FRONTIER.Spine.Ray
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.Pi

/-!
# Polynomial tests on the odd ray

On A we identify sequences that agree outside a finite subset of A.
The leading-term estimate used by ZETA_FRONTIER is stronger than
nonvanishing as a function. It gives eventual nonvanishing at the
actual samples, with a cutoff that may depend on the polynomial.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddSpecialisation

open Filter

/-- Polynomial coefficients are evaluated at the moving index r. -/
def indexMap (A : Set ℕ) : Polynomial ℂ →+* ShiftGerm A :=
  (toShiftGerm A).comp (RingHom.pi (f := fun _ : ℕ => ℂ)
    fun r => Polynomial.evalRingHom (r : ℂ))

scoped instance polynomialAlgebra (A : Set ℕ) : Algebra (Polynomial ℂ) (ShiftGerm A) :=
  (indexMap A).toAlgebra

theorem indexMap_X (A : Set ℕ) :
    indexMap A Polynomial.X = toShiftGerm A (fun r => (r : ℂ)) := by
  change toShiftGerm A (fun r => Polynomial.eval (r : ℂ) Polynomial.X) = _
  apply congrArg (toShiftGerm A)
  funext r
  exact Polynomial.eval_X

private def outerEval (A : Set ℕ) : Polynomial Test →+* ShiftGerm A :=
  (toShiftGerm A).comp (RingHom.pi (f := fun _ : ℕ => ℂ) fun r =>
    Polynomial.eval₂RingHom (MvPolynomial.aeval (shiftedJet r) : Test →ₐ[ℂ] ℂ).toRingHom
      (r : ℂ))

/-- Move the index variable from the coefficient ring to the outside,
so that the existing leading-term theorem applies. -/
private theorem compare_eval (A : Set ℕ) (P : MvPolynomial (Option Index) ℂ) :
    MvPolynomial.eval₂Hom (indexMap A) (jetGerm A)
        (MvPolynomial.optionEquivRight ℂ Index P) =
      outerEval A (MvPolynomial.optionEquivLeft ℂ Index P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.optionEquivRight_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.optionEquivLeft_C]
    change toShiftGerm A (fun r => Polynomial.eval (r : ℂ) (Polynomial.C c)) =
      toShiftGerm A (FixedOrderZero.specialize (Polynomial.C (MvPolynomial.C c)))
    apply congrArg (toShiftGerm A)
    funext r
    rw [Polynomial.eval_C, FixedOrderZero.specialize, Polynomial.eval₂_C]
    change c = MvPolynomial.aeval (shiftedJet r) (MvPolynomial.C c : Test)
    simp
  | add P Q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, hp]
    refine congrArg (fun z : ShiftGerm A =>
      outerEval A (MvPolynomial.optionEquivLeft ℂ Index P) * z) ?_
    cases i with
    | none =>
      rw [MvPolynomial.optionEquivRight_X_none, MvPolynomial.eval₂Hom_C,
        indexMap_X, MvPolynomial.optionEquivLeft_X_none]
      change toShiftGerm A (fun r => (r : ℂ)) =
        toShiftGerm A (FixedOrderZero.specialize Polynomial.X)
      apply congrArg (toShiftGerm A)
      funext r
      rw [FixedOrderZero.specialize, Polynomial.eval₂_X]
    | some i =>
      rw [MvPolynomial.optionEquivRight_X_some, MvPolynomial.eval₂Hom_X',
        MvPolynomial.optionEquivLeft_X_some]
      change toShiftGerm A (fun r => shiftedJet r i) =
        toShiftGerm A (FixedOrderZero.specialize (Polynomial.C (MvPolynomial.X i)))
      apply congrArg (toShiftGerm A)
      funext r
      rw [FixedOrderZero.specialize, Polynomial.eval₂_C]
      change shiftedJet r i = MvPolynomial.aeval (shiftedJet r) (MvPolynomial.X i : Test)
      rw [MvPolynomial.aeval_X]

private theorem outer_unit (A : Set ℕ) {Q : Polynomial Test} (hQ : Q ≠ 0) :
    IsUnit (outerEval A Q) := by
  let f := FixedOrderZero.specialize Q
  obtain ⟨B, hB⟩ := eventually_atTop.mp (FixedOrderZero.specialize_eventually_ne hQ)
  have he : ∀ᶠ r in cofinite ⊓ principal A, f r ≠ 0 := by
    filter_upwards [(Set.finite_lt_nat B).eventually_cofinite_notMem.filter_mono
      (show cofinite ⊓ principal A ≤ cofinite from inf_le_left)] with r hr
    change ¬ r < B at hr
    exact hB r (le_of_not_gt hr)
  have hm : toShiftGerm A f * toShiftGerm A (fun r => (f r)⁻¹) = 1 := by
    rw [← map_mul, ← map_one (toShiftGerm A)]
    apply Germ.coe_eq.mpr
    filter_upwards [he] with r hr
    change f r * (f r)⁻¹ = 1
    exact mul_inv_cancel₀ hr
  change IsUnit (toShiftGerm A f)
  exact ⟨⟨toShiftGerm A f, toShiftGerm A (fun r => (f r)⁻¹), hm,
    (mul_comm _ _).trans hm⟩, rfl⟩

theorem test_unit (A : Set ℕ) {P : MvPolynomial Index (Polynomial ℂ)} (hp : P ≠ 0) :
    IsUnit (MvPolynomial.aeval (jetGerm A) P) := by
  obtain ⟨Q, rfl⟩ := (MvPolynomial.optionEquivRight ℂ Index).surjective P
  change IsUnit (MvPolynomial.eval₂Hom (indexMap A) (jetGerm A)
    (MvPolynomial.optionEquivRight ℂ Index Q))
  rw [compare_eval]
  apply outer_unit
  intro h
  have hQ : Q = 0 := (MvPolynomial.optionEquivLeft ℂ Index).injective
    (h.trans (map_zero (MvPolynomial.optionEquivLeft ℂ Index)).symm)
  exact hp (by rw [hQ, map_zero])

theorem polynomial_independent {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (Polynomial ℂ) (jetGerm A) := by
  have : (cofinite ⊓ principal A).NeBot := hA.cofinite_inf_principal_neBot
  apply algebraicIndependent_iff.mpr
  intro P he
  by_contra hp
  exact (test_unit A hp).ne_zero he

end Secondgen.Admission.OZDIAsym.OddSpecialisation

end
