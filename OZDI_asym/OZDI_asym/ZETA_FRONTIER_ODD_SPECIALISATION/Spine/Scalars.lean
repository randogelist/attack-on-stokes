import OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.Spine.Polynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Algebraic.Basic

/-! Evaluate ℂ(T) on the index set and restrict the family to derivative order zero. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.OddSpecialisation

theorem denominator_unit (A : Set ℕ) (q : nonZeroDivisors (Polynomial ℂ)) :
    IsUnit (indexMap A q.val) := by
  have hn : q.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  have hc : (MvPolynomial.C q.val : MvPolynomial Index (Polynomial ℂ)) ≠ 0 :=
    fun h => hn (MvPolynomial.C_eq_zero.mp h)
  have hu := test_unit A hc
  rw [MvPolynomial.aeval_C] at hu
  exact hu

/-- Rational functions act via evaluation at r away from their finite set of poles. -/
def rationalMap (A : Set ℕ) : RatFunc ℂ →+* ShiftGerm A :=
  IsLocalization.lift (S := RatFunc ℂ) (g := indexMap A) (denominator_unit A)

scoped instance rationalAlgebra (A : Set ℕ) : Algebra (RatFunc ℂ) (ShiftGerm A) :=
  (rationalMap A).toAlgebra

theorem rationalMap_poly (A : Set ℕ) (p : Polynomial ℂ) :
    rationalMap A (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) = indexMap A p :=
  IsLocalization.lift_eq (S := RatFunc ℂ) (g := indexMap A) (denominator_unit A) p

theorem rationalMap_X (A : Set ℕ) :
    algebraMap (RatFunc ℂ) (ShiftGerm A)
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
        toShiftGerm A (fun r => (r : ℂ)) :=
  (rationalMap_poly A Polynomial.X).trans (indexMap_X A)

theorem jets_independent {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (RatFunc ℂ) (jetGerm A) := by
  let tower : IsScalarTower (Polynomial ℂ) (RatFunc ℂ) (ShiftGerm A) :=
    IsScalarTower.of_algebraMap_eq fun p => (rationalMap_poly A p).symm
  let alg : Algebra.IsAlgebraic (Polynomial ℂ) (RatFunc ℂ) :=
    IsLocalization.isAlgebraic (RatFunc ℂ) (nonZeroDivisors (Polynomial ℂ))
  exact (polynomial_independent hA).extendScalars (RatFunc ℂ)

/-- The order-zero family, with r and k both starting at zero. -/
def oddSequence (A : Set ℕ) (k : ℕ) : ShiftGerm A :=
  toShiftGerm A (fun r => riemannZeta ((2 * (r + k) + 3 : ℕ) : ℂ))

/-- The sampled order-zero coordinates are exactly those of ZETA_FRONTIER. -/
theorem odd_on_ray (A : Set ℕ) (k : ℕ) :
    oddSequence A k = toShiftGerm A (fun r =>
      ZetaFrontier.values (ZetaFrontier.ray r) (k, 0)) := by
  unfold oddSequence
  apply congrArg (toShiftGerm A)
  funext r
  rw [ZetaFrontier.values_ray, Nat.add_comm r k]
  simp [shiftedJet, zetaJet]

theorem odd_eq (A : Set ℕ) : oddSequence A = jetGerm A ∘ (fun k : ℕ => (k, 0)) := by
  funext k
  rw [odd_on_ray]
  change toShiftGerm A (fun r => ZetaFrontier.values (ZetaFrontier.ray r) (k, 0)) =
    toShiftGerm A (fun r => shiftedJet r (k, 0))
  apply congrArg (toShiftGerm A)
  funext r
  rw [ZetaFrontier.values_ray]

theorem independent {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (RatFunc ℂ) (oddSequence A) := by
  rw [odd_eq]
  exact (jets_independent hA).comp (fun k : ℕ => (k, 0))
    (fun _ _ h => congrArg Prod.fst h)

end Secondgen.Admission.OZDIAsym.OddSpecialisation

end
