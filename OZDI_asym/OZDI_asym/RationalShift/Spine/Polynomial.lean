import OZDI_asym.Density
import OZDI_asym.FixedOrderZero.Leading
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.Pi

/-! Polynomial coefficients evaluated at the moving index, for all jet orders. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.RationalShift

open Filter FixedOrderZero

/-- The indeterminate is sent to the sequence r ↦ r. -/
def indexMap (A : Set ℕ) : Polynomial ℚ →+* ShiftGerm A :=
  (toShiftGerm A).comp (RingHom.pi (f := fun _ : ℕ => ℂ)
    fun r => Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (r : ℂ))

scoped instance polynomialAlgebra (A : Set ℕ) : Algebra (Polynomial ℚ) (ShiftGerm A) :=
  (indexMap A).toAlgebra

theorem indexMap_X (A : Set ℕ) :
    indexMap A Polynomial.X = toShiftGerm A (fun r => (r : ℂ)) := by
  change toShiftGerm A (fun r => Polynomial.eval₂ (algebraMap ℚ ℂ) (r : ℂ) Polynomial.X) = _
  apply congrArg (toShiftGerm A)
  funext r
  exact Polynomial.eval₂_X _ _

/-- Put the index variable on the outside, as required by the leading-term lemma. -/
private def outer (P : MvPolynomial (Option Index) ℚ) : Polynomial Test :=
  MvPolynomial.optionEquivLeft ℂ Index (MvPolynomial.map (algebraMap ℚ ℂ) P)

private theorem outer_ne {P : MvPolynomial (Option Index) ℚ} (hp : P ≠ 0) :
    outer P ≠ 0 := by
  have hm : Function.Injective
      (MvPolynomial.map (σ := Option Index) (algebraMap ℚ ℂ)) :=
    MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective
  intro he
  apply hp
  apply hm
  apply (MvPolynomial.optionEquivLeft ℂ Index).injective
  rw [map_zero, map_zero]
  exact he

private def specializeHom (A : Set ℕ) : Polynomial Test →+* ShiftGerm A :=
  (toShiftGerm A).comp (RingHom.pi (f := fun _ : ℕ => ℂ) fun r =>
    Polynomial.eval₂RingHom (MvPolynomial.aeval (shiftedJet r) : Test →ₐ[ℂ] ℂ).toRingHom
      (r : ℂ))

private theorem compare_eval (A : Set ℕ) (P : MvPolynomial (Option Index) ℚ) :
    MvPolynomial.eval₂Hom (indexMap A) (jetGerm A)
        (MvPolynomial.optionEquivRight ℚ Index P) =
      specializeHom A (outer P) := by
  unfold outer
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.optionEquivRight_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.map_C, MvPolynomial.optionEquivLeft_C]
    change toShiftGerm A (fun r => Polynomial.eval₂ (algebraMap ℚ ℂ) (r : ℂ)
      (Polynomial.C c)) = toShiftGerm A (specialize
        (Polynomial.C (MvPolynomial.C (algebraMap ℚ ℂ c))))
    apply congrArg (toShiftGerm A)
    funext r
    rw [specialize, Polynomial.eval₂_C, Polynomial.eval₂_C]
    change algebraMap ℚ ℂ c = MvPolynomial.aeval (shiftedJet r)
      (MvPolynomial.C (algebraMap ℚ ℂ c) : Test)
    simp
  | add P Q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X P i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X]
    refine congrArg (fun z : ShiftGerm A => specializeHom A (outer P) * z) ?_
    cases i with
    | none =>
      rw [MvPolynomial.optionEquivRight_X_none, MvPolynomial.eval₂Hom_C,
        indexMap_X, MvPolynomial.optionEquivLeft_X_none]
      change toShiftGerm A (fun r => (r : ℂ)) = toShiftGerm A (specialize Polynomial.X)
      apply congrArg (toShiftGerm A)
      funext r
      rw [specialize, Polynomial.eval₂_X]
    | some i =>
      rw [MvPolynomial.optionEquivRight_X_some, MvPolynomial.eval₂Hom_X',
        MvPolynomial.optionEquivLeft_X_some]
      change toShiftGerm A (fun r => shiftedJet r i) =
        toShiftGerm A (specialize (Polynomial.C (MvPolynomial.X i)))
      apply congrArg (toShiftGerm A)
      funext r
      rw [specialize, Polynomial.eval₂_C]
      change shiftedJet r i = MvPolynomial.aeval (shiftedJet r) (MvPolynomial.X i : Test)
      rw [MvPolynomial.aeval_X]

/-- The inverse can be assigned arbitrary values at the finitely many zeros. -/
private theorem specialize_unit (A : Set ℕ) {Q : Polynomial Test} (hQ : Q ≠ 0) :
    IsUnit (specializeHom A Q) := by
  let f := specialize Q
  have hm : toShiftGerm A f * toShiftGerm A (fun r => (f r)⁻¹) = 1 := by
    rw [← map_mul, ← map_one (toShiftGerm A)]
    apply Germ.coe_eq.mpr
    obtain ⟨B, hB⟩ := eventually_atTop.mp (specialize_eventually_ne hQ)
    filter_upwards [(Set.finite_lt_nat B).eventually_cofinite_notMem.filter_mono
      (show cofinite ⊓ principal A ≤ cofinite from inf_le_left)] with r hr
    change ¬ r < B at hr
    change specialize Q r * (specialize Q r)⁻¹ = 1
    exact mul_inv_cancel₀ (hB r (le_of_not_gt hr))
  change IsUnit (toShiftGerm A f)
  exact ⟨⟨toShiftGerm A f, toShiftGerm A (fun r => (f r)⁻¹), hm,
    (mul_comm _ _).trans hm⟩, rfl⟩

theorem test_unit (A : Set ℕ) {P : MvPolynomial Index (Polynomial ℚ)} (hp : P ≠ 0) :
    IsUnit (MvPolynomial.aeval (jetGerm A) P) := by
  obtain ⟨Q, rfl⟩ := (MvPolynomial.optionEquivRight ℚ Index).surjective P
  have hQ : Q ≠ 0 := fun h => hp (by rw [h, map_zero])
  change IsUnit (MvPolynomial.eval₂Hom (indexMap A) (jetGerm A)
    (MvPolynomial.optionEquivRight ℚ Index Q))
  rw [compare_eval]
  exact specialize_unit A (outer_ne hQ)

theorem polynomial_independent {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (Polynomial ℚ) (jetGerm A) := by
  letI : (cofinite ⊓ principal A).NeBot := hA.cofinite_inf_principal_neBot
  apply algebraicIndependent_iff.mpr
  intro P he
  by_contra hp
  exact (test_unit A hp).ne_zero he

end Secondgen.Admission.OZDIAsym.RationalShift

end
