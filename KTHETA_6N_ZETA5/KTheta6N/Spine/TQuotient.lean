import KTheta6N.Spine.ATail

/-!
Integer lift and degree of the actual frozen tail quotient. Candidate proof
bodies for the external native Lean run: no local compilation or audit.
The degree bound below covers the wider range k ≤ 12n used by ATail.
-/

open Polynomial Finset
open scoped BigOperators
namespace KTheta.TailNext.Quotient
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

/-- Every actual monic quotient has an integral-polynomial lift. -/
theorem quotient_integerLift (n k : ℕ) :
    ∃ Z : ℤ[X], Z.map (Int.castRingHom ℚ) = Family.quotient n k := by
  refine ⟨(DInt n ^ 4 * X^k) /ₘ TInt n, ?_⟩
  rw [map_divByMonic _ (TInt_monic n)]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    DInt_map, TInt_map, Family.quotient]

/-- The quotient's actual coefficients are p-integral for every prime. -/
theorem quotient_gauss (n k p : ℕ) [Fact p.Prime] :
    Apery.GV p (Family.quotient n k) 0 := by
  obtain ⟨Z, hZ⟩ := quotient_integerLift n k
  rw [← hZ]
  intro e
  rw [Polynomial.coeff_map]
  have hcast : Int.castRingHom ℚ = algebraMap ℤ ℚ := Subsingleton.elim _ _
  rw [hcast]
  simpa using (Apery.VG.intCast (p := p) (Z.coeff e))

/-- The retained monic denominator has exact degree 7n. -/
theorem retainedDenominator_degree (n : ℕ) : (Family.T n).natDegree = 7*n := by
  unfold Family.T Family.poles
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    Nat.card_Icc]
  omega

/-- A bound valid for the entire wider k-window of the existing tail bridge. -/
theorem quotient_degree_le (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ 12*n) :
    (Family.quotient n k).natDegree ≤ 9*n := by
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

end
end KTheta.TailNext.Quotient
