import KTheta6N.Spine.KThetaTailQuotientDegree

/-!
# Integer lift for the actual retained-pole quotient

Candidate proof for native external Lean 4.33.0; no local Lean run or axiom
audit. This proves the quotient integer-lift input from monic polynomial
division over ℤ, provided all bodies elaborate. The Bernoulli moment bound
remains a separate, explicitly named premise.
-/
open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.TailIntegerLift
noncomputable section

def DInt (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Icc 1 n, ((X : ℤ[X]) + C ((j : ℤ)^2))

def TInt (n : ℕ) : ℤ[X] :=
  ∏ j ∈ Family.poles n, ((X : ℤ[X]) + C ((j : ℤ)^2))

theorem TInt_monic (n : ℕ) : (TInt n).Monic := by
  unfold TInt
  exact monic_prod_of_monic _ _ fun j _ => monic_X_add_C _

theorem DInt_map (n : ℕ) : (DInt n).map (Int.castRingHom ℚ) = Family.D n := by
  simp [DInt, Family.D, Polynomial.map_prod]

theorem TInt_map (n : ℕ) : (TInt n).map (Int.castRingHom ℚ) = Family.T n := by
  simp [TInt, Family.T, Polynomial.map_prod]

/-- Exact integral lift of every actual quotient, with no prime restriction. -/
theorem quotient_integerLift (n k : ℕ) :
    ∃ Z : ℤ[X], Z.map (Int.castRingHom ℚ) = Family.quotient n k := by
  refine ⟨(DInt n ^ 4 * X^k) /ₘ TInt n, ?_⟩
  rw [map_divByMonic _ (TInt_monic n)]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    DInt_map, TInt_map, Family.quotient]

/-- The eventual integer-lift input from the quotient-degree reduction. -/
theorem quotientIntegerLift : TailQuotientDegree.QuotientIntegerLift := by
  exact Filter.Eventually.of_forall (fun n k _ => quotient_integerLift n k)

/-- Conditional tail endpoint with only the bounded Bernoulli-moment premise
remaining explicitly. The candidate global pole grouping is imported. -/
theorem tailCoefficients_of_boundedMoments
    (hM : TailQuotientDegree.BoundedMomentsIntegral) :
    CustomChain.TailCoefficients :=
  TailQuotientDegree.tailCoefficients_of_integerLift_and_boundedMoments
    quotientIntegerLift hM

end
end KTheta.TailIntegerLift
