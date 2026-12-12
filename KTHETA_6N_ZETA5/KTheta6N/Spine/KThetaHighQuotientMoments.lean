import KTheta6N.Spine.KThetaHighUnpaired

/-!
High-band Bernoulli and actual quotient-moment bounds.

These are candidate proofs for the external Lean build. No local Lean run or
a theorem audit was performed. In particular, the results here do not establish
any of the outstanding high-band determinant inequalities.
-/

open Polynomial Finset
open scoped BigOperators

namespace KTheta.HighQuotientMoments
noncomputable section

/-- The constant denominator in the moment formula is a p-unit for p > 3. -/
theorem inverse_twenty_four_integral (p : ℕ) [Fact p.Prime]
    (hp : 3 < p) : Apery.VG p ((24 : ℚ)⁻¹) 0 := by
  have h2 : Apery.VG p ((2 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 2 (by omega) (by omega)
  have h3 : Apery.VG p ((3 : ℚ)⁻¹) 0 :=
    Phase3High.inverse_below_prime p 3 (by omega) (by omega)
  have heq : (24 : ℚ)⁻¹ = ((2 : ℚ)⁻¹)^3 * ((3 : ℚ)⁻¹) := by
    norm_num
  rw [heq]
  simpa only [mul_zero, zero_add] using (h2.pow 3).mul h3

/-- Regardless of the index, the actual moment has p-depth at least −1. -/
theorem moment_lower_bound (p e : ℕ) [Fact p.Prime] (hp : 3 < p) :
    Apery.VG p (Family.moment e) (-1) := by
  have hsign : Apery.VG p ((-1 : ℚ)^e) 0 := by
    simpa using (Apery.VG.intCast (p := p) (-1)).pow e
  have hb := TailBernoulli.bernoulli_lower_bound p e
  have heq : 2*(e+1)=2*e+2 := by omega
  rw [heq] at hb
  have h1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have h2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have h3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
  have h := ((((hsign.mul hb).mul h1).mul h2).mul h3).mul
    (inverse_twenty_four_integral p hp)
  simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero] using h

/-- Below four times p−1 the only positive multiples are the first three. -/
theorem even_multiple_cases (p e : ℕ) (hp : 3 < p)
    (he : e+3 < 2*p) (hdiv : p-1 ∣ 2*(e+1)) :
    2*(e+1) = p-1 ∨ 2*(e+1) = 2*(p-1) ∨
      2*(e+1) = 3*(p-1) := by
  obtain ⟨k, hk⟩ := hdiv
  have hm0 : 0 < 2*(e+1) := by omega
  have hm4 : 2*(e+1) < 4*(p-1) := by omega
  have hk0 : 0 < k := by
    by_contra h
    have hkz : k = 0 := by omega
    simp [hkz] at hk
  have hk3 : k ≤ 3 := by
    by_contra h
    have hm := Nat.mul_le_mul_left (p-1) (show 4 ≤ k by omega)
    nlinarith [hk]
  have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with h1 | h2 | h3
  · left
    simpa [h1] using hk
  · right; left
    simpa [h2, Nat.mul_comm] using hk
  · right; right
    simpa [h3, Nat.mul_comm] using hk

/-- The p factor in one of the three consecutive factors cancels the possible
Bernoulli denominator. This is the high-band polynomial-corner cutoff. -/
theorem moment_integral_below_corner (p e : ℕ) [Fact p.Prime]
    (hp : 3 < p) (he : e+3 < 2*p) :
    Apery.VG p (Family.moment e) 0 := by
  have h24 := inverse_twenty_four_integral p hp
  have hsign : Apery.VG p ((-1 : ℚ)^e) 0 := by
    simpa using (Apery.VG.intCast (p := p) (-1)).pow e
  have heq : 2*(e+1)=2*e+2 := by omega
  by_cases hd : p-1 ∣ 2*(e+1)
  · have hm := even_multiple_cases p e hp he hd
    have hb := TailBernoulli.bernoulli_lower_bound p e
    rw [heq] at hb
    rcases hm with hm | hm | hm
    · have hfac1eq : 2*e+3 = p := by omega
      have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 1 := by
        rw [hfac1eq]
        simpa only [zpow_one, Int.cast_one] using
          Apery.VG.primePow (p := p) (1 : ℤ)
      have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
      simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
        neg_add_cancel] using h
    · have hfac2eq : 2*e+4 = 2*p := by omega
      have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 1 := by
        rw [hfac2eq, Nat.cast_mul]
        have h := (Apery.VG.natCast (p := p) 2).mul
          (Apery.VG.primePow (p := p) (1 : ℤ))
        simpa only [zpow_one, Int.cast_one, zero_add] using h
      have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
      simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
        neg_add_cancel] using h
    · have hfac3eq : 2*e+5 = 3*p := by omega
      have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
      have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 1 := by
        rw [hfac3eq, Nat.cast_mul]
        have h := (Apery.VG.natCast (p := p) 3).mul
          (Apery.VG.primePow (p := p) (1 : ℤ))
        simpa only [zpow_one, Int.cast_one, zero_add] using h
      have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
      simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero,
        neg_add_cancel] using h
  · have hb := TailBernoulli.bernoulli_integral_of_not_dvd p e hd
    rw [heq] at hb
    have hfac1 : Apery.VG p (((2*e+3 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have hfac2 : Apery.VG p (((2*e+4 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have hfac3 : Apery.VG p (((2*e+5 : ℕ) : ℚ)) 0 := Apery.VG.natCast _
    have h := ((((hsign.mul hb).mul hfac1).mul hfac2).mul hfac3).mul h24
    simpa only [Family.moment, div_eq_mul_inv, zero_add, add_zero] using h

/-- The sharper degree estimate records the dependence on the matrix
index; the fixed 9n−2 bound alone cannot locate the corner. -/
theorem quotient_degree_sharp (n k : ℕ) :
    (Family.quotient n k).natDegree ≤ k - 3*n := by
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
    rw [natDegree_divByMonic _ (NormMiddle.T_monic n),
      TailQuotientDegree.retainedDenominator_degree]
  omega

/-- Outside the polynomial corner, the actual monic quotient moment is
p-integral. The cutoff is expressed without truncated natural subtraction. -/
theorem quotientMoment_below_corner (n p k : ℕ) [Fact p.Prime]
    (hp : 3 < p) (hk : k+3 < 3*n+2*p) :
    Apery.VG p (Family.polyMoment (Family.quotient n k)) 0 := by
  apply TailMomentReduction.polyMoment_integral_of_support p (Family.quotient n k)
  · exact TailQuotientDegree.gauss_of_integer_lift p (Family.quotient n k)
      (TailIntegerLift.quotient_integerLift n k)
  · intro e he
    have hd := quotient_degree_sharp n k
    have hedeg : e ≤ (Family.quotient n k).natDegree := by
      by_contra hgt
      have hz : (Family.quotient n k).coeff e = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact (Polynomial.mem_support_iff.mp he) hz
    apply moment_integral_below_corner p e hp
    omega

/-- The quotient contribution is p-integral throughout the third high band.
This addresses the quotient term only, not the pole-cluster determinant. -/
theorem quotientMoment_third_band (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 16*n < 3*p) (hk : k ≤ 12*n-2) :
    Apery.VG p (Family.polyMoment (Family.quotient n k)) 0 := by
  have hp3 : 3 < p := by omega
  apply quotientMoment_below_corner n p k hp3
  omega

/-- A uniform depth −1 estimate for the whole actual quotient moment. -/
theorem quotientMoment_lower_bound (n p k : ℕ) [Fact p.Prime]
    (hp : 3 < p) :
    Apery.VG p (Family.polyMoment (Family.quotient n k)) (-1) := by
  have hQ : Apery.GV p (Family.quotient n k) 0 :=
    TailQuotientDegree.gauss_of_integer_lift p (Family.quotient n k)
      (TailIntegerLift.quotient_integerLift n k)
  unfold Family.polyMoment Polynomial.sum
  apply Apery.VG.sum
  intro e he
  have h := (hQ e).mul (moment_lower_bound p e hp)
  simpa only [zero_add] using h

/-- A single p clears the denominator of every actual quotient moment. -/
theorem quotientMoment_mul_prime_integral (n p k : ℕ) [Fact p.Prime]
    (hp : 3 < p) :
    Apery.VG p ((p : ℚ) * Family.polyMoment (Family.quotient n k)) 0 := by
  have hp1 : Apery.VG p (p : ℚ) 1 := by
    simpa only [zpow_one, Int.cast_one] using
      Apery.VG.primePow (p := p) (1 : ℤ)
  have h := hp1.mul (quotientMoment_lower_bound n p k hp)
  simpa only [add_neg_cancel] using h

/-- In a row below the corner, all actual quotient entries are integral. -/
theorem quotient_row_integral (n p : ℕ) [Fact p.Prime]
    (hp : 3 < p) (i j : Fin (6*n))
    (hi : i.val+3*n+2 < 2*p) :
    Apery.VG p (Family.polyMoment (Family.quotient n (i.val+j.val))) 0 := by
  apply quotientMoment_below_corner n p (i.val+j.val) hp
  have hj := j.isLt
  omega

end
end KTheta.HighQuotientMoments
