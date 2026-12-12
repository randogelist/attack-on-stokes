import KTheta6N.Spine.KThetaTailMomentReduction

/-!
# Tail quotient degree and support reduction

Candidate proof bodies; no local Lean compilation or axiom audit. The
Bernoulli denominator theorem and integral lifting of the actual quotient
remain explicit and unresolved. This module does not use finite computation
to represent a universal bound.
-/

open Polynomial Finset Filter
open scoped BigOperators
namespace KTheta.TailQuotientDegree
noncomputable section

/-- Exact degree of the monic retained-pole denominator. -/
theorem retainedDenominator_degree (n : ℕ) : (Family.T n).natDegree = 7*n := by
  unfold Family.T Family.poles
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.card_Icc]
  omega

/-- The frozen quotient has degree at most 9n-2 for every matrix moment. -/
theorem quotient_degree (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 12*n-2) :
    (Family.quotient n k).natDegree ≤ 9*n-2 := by
  have hD : (Family.D n ^ 4).natDegree = 4*n := by
    simp only [natDegree_pow, NormMiddle.D_eq, Apery.natDegree_D]
  have hnum : (Family.D n ^ 4 * X^k).natDegree ≤ 4*n+k := by
    have h : (Family.D n ^ 4 * X^k).natDegree ≤
        (Family.D n ^ 4).natDegree + (X^k : ℚ[X]).natDegree :=
      Polynomial.natDegree_mul_le
    simpa only [hD, natDegree_X_pow] using h
  have hquot : (Family.quotient n k).natDegree =
      (Family.D n ^ 4 * X^k).natDegree - 7*n := by
    unfold Family.quotient
    rw [natDegree_divByMonic _ (NormMiddle.T_monic n), retainedDenominator_degree]
  omega

/-- An explicitly lifted integer polynomial has p-integral coefficients. -/
theorem gauss_of_integer_lift (p : ℕ) [Fact p.Prime] (Q : ℚ[X])
    (h : ∃ Z : ℤ[X], Z.map (Int.castRingHom ℚ) = Q) : Apery.GV p Q 0 := by
  obtain ⟨Z, rfl⟩ := h
  intro e
  rw [Polynomial.coeff_map]
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  rw [hcast]
  simpa using (Apery.VG.intCast (p := p) (Z.coeff e))

/-- Integer-lift existence is still a separate monic-division input. -/
def QuotientIntegerLift : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ 12*n-2 →
    ∃ Z : ℤ[X], Z.map (Int.castRingHom ℚ) = Family.quotient n k

/-- The exact bounded-index Bernoulli obligation remains explicit. -/
def BoundedMomentsIntegral : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p →
    ∀ e : ℕ, e ≤ 9*n-2 → Apery.VG p (Family.moment e) 0

/-- Bounded moments control all indices actually occurring in the quotient. -/
theorem supportMoments_of_bounded (h : BoundedMomentsIntegral) :
    TailMomentReduction.QuotientSupportMomentsIntegral := by
  filter_upwards [h, eventually_ge_atTop (1:ℕ)] with n hn hn1
  intro p hp htail k hk e he
  have hd := quotient_degree n k hn1 hk
  have hedeg : e ≤ (Family.quotient n k).natDegree := by
    by_contra hgt
    have hz : (Family.quotient n k).coeff e = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact (Polynomial.mem_support_iff.mp he) hz
  exact hn p hp htail e (by omega)

/-- Integer lifts of the actual monic quotients give the coefficient input. -/
theorem quotientCoefficients_of_integerLift (h : QuotientIntegerLift) :
    TailMomentReduction.QuotientCoefficientsIntegral := by
  filter_upwards [h] with n hn
  intro p hp htail k hk
  letI : Fact p.Prime := ⟨hp⟩
  exact gauss_of_integer_lift p (Family.quotient n k) (hn k hk)

/-- Conditional exact endpoint with the integer monic-division and bounded
Bernoulli moment statements displayed as separate premises. -/
theorem tailCoefficients_of_integerLift_and_boundedMoments
    (hQ : QuotientIntegerLift) (hM : BoundedMomentsIntegral) :
    CustomChain.TailCoefficients :=
  TailMomentReduction.tailCoefficients_of_support
    (quotientCoefficients_of_integerLift hQ) (supportMoments_of_bounded hM)

end
end KTheta.TailQuotientDegree
