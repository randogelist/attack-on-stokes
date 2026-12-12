import KTheta6N.Spine.P2High

/-!
Candidate exact pole-pair decomposition. No Lean compiler has checked this
module. The valuation theorem keeps the harmonic, fourth-power, and
reciprocal congruences explicit. It does not establish high coefficients.
-/

namespace KTheta.Phase3High

noncomputable section

/-- A rational identity isolating the fifth-harmonic congruence that drives
the cancellation of a pair of pole constants. -/
theorem poleConst_pair_identity (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Family.poleConst a - Family.poleConst b =
      -((a : ℚ)^4) * (Family.harmonic5 a - Family.harmonic5 b -
        1 / (a : ℚ)^5) +
      ((b : ℚ)^4 - (a : ℚ)^4) * Family.harmonic5 b -
        ((a : ℚ) + (b : ℚ)) / (2 * (a : ℚ) * (b : ℚ)) := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  unfold Family.poleConst
  field_simp [haQ, hbQ] <;> ring

/-- The displayed valuation assumptions imply cancellation of the constant
parts. For complementary low poles, the last two assumptions should follow
from a+b=p; the harmonic congruence is the remaining substantive input. -/
theorem poleConst_pair_depth_of_congruences
    (p a b : ℕ) [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    (hH : Apery.VG p (Family.harmonic5 a - Family.harmonic5 b -
      1 / (a : ℚ)^5) 1)
    (hpow : Apery.VG p ((b : ℚ)^4 - (a : ℚ)^4) 1)
    (hHb : Apery.VG p (Family.harmonic5 b) 0)
    (hrec : Apery.VG p (((a : ℚ) + (b : ℚ)) /
      (2 * (a : ℚ) * (b : ℚ))) 1) :
    Apery.VG p (Family.poleConst a - Family.poleConst b) 1 := by
  rw [poleConst_pair_identity a b ha hb]
  have ha4 : Apery.VG p ((a : ℚ)^4) 0 := by
    simpa using (Apery.VG.natCast (p := p) a).pow 4
  have ht1 : Apery.VG p (-((a : ℚ)^4) *
      (Family.harmonic5 a - Family.harmonic5 b - 1 / (a : ℚ)^5)) 1 := by
    simpa only [zero_add, neg_mul] using (ha4.mul hH).neg
  have ht2 : Apery.VG p (((b : ℚ)^4 - (a : ℚ)^4) * Family.harmonic5 b) 1 := by
    simpa only [add_zero] using hpow.mul hHb
  exact (ht1.add ht2).sub hrec

/-- A nonzero natural number below a prime has a p-integral inverse. -/
theorem inverse_below_prime (p a : ℕ) [Fact p.Prime]
    (ha : 1 ≤ a) (hap : a < p) : Apery.VG p ((a : ℚ)⁻¹) 0 := by
  have hnot : ¬ p ∣ a := by
    intro hd
    have hle := Nat.le_of_dvd (by omega : 0 < a) hd
    omega
  have hv : padicValRat p (a : ℚ) = 0 := by
    have hzero : padicValNat p a = 0 :=
      padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnot))
    simp only [padicValRat.of_nat, hzero, Nat.cast_zero]
  have hvQ : (padicValRat p (a : ℚ) : ℚ) ≤ 0 := by simp [hv]
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  simpa using Apery.VG.inv (p := p) haQ hvQ

/-- Complementary low pole indices have fourth powers congruent modulo p. -/
theorem fourth_power_depth_of_complement (p a b : ℕ) [Fact p.Prime]
    (hab : a + b = p) :
    Apery.VG p ((b : ℚ)^4 - (a : ℚ)^4) 1 := by
  have habQ : (a : ℚ) + (b : ℚ) = (p : ℚ) := by exact_mod_cast hab
  have hs : Apery.VG p ((a : ℚ) + (b : ℚ)) 1 := by
    rw [habQ]
    simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
  have hd : Apery.VG p ((b : ℚ) - (a : ℚ)) 0 :=
    (Apery.VG.natCast (p := p) b).sub (Apery.VG.natCast (p := p) a)
  have hq : Apery.VG p ((a : ℚ)^2 + (b : ℚ)^2) 0 := by
    have ha : Apery.VG p ((a : ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) a).pow 2
    have hb : Apery.VG p ((b : ℚ)^2) 0 := by
      simpa using (Apery.VG.natCast (p := p) b).pow 2
    exact ha.add hb
  rw [show (b : ℚ)^4 - (a : ℚ)^4 =
    ((b : ℚ) - (a : ℚ)) * ((a : ℚ) + (b : ℚ)) *
      ((a : ℚ)^2 + (b : ℚ)^2) by ring]
  simpa only [zero_add, add_zero] using (hd.mul hs).mul hq

/-- Complementary low poles have a p-divisible reciprocal correction. -/
theorem reciprocal_correction_of_complement (p a b : ℕ) [Fact p.Prime]
    (hp2 : 2 < p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hap : a < p) (hbp : b < p) (hab : a + b = p) :
    Apery.VG p (((a : ℚ) + (b : ℚ)) /
      (2 * (a : ℚ) * (b : ℚ))) 1 := by
  have habQ : (a : ℚ) + (b : ℚ) = (p : ℚ) := by exact_mod_cast hab
  have hs : Apery.VG p ((a : ℚ) + (b : ℚ)) 1 := by
    rw [habQ]
    simpa only [zpow_one, Int.cast_one] using Apery.VG.primePow (p := p) (1 : ℤ)
  have h2 := inverse_below_prime p 2 (by omega) hp2
  have haInv := inverse_below_prime p a ha hap
  have hbInv := inverse_below_prime p b hb hbp
  have h := ((hs.mul h2).mul haInv).mul hbInv
  have he : (((a : ℚ) + (b : ℚ)) / (2 * (a : ℚ) * (b : ℚ))) =
      (((a : ℚ) + (b : ℚ)) * (2 : ℚ)⁻¹ * (a : ℚ)⁻¹ * (b : ℚ)⁻¹) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  simpa only [add_zero, Nat.cast_ofNat] using h

/-- All algebraic terms of low complementary pairs cancel once the single
fifth-harmonic congruence is supplied. This does not prove that congruence. -/
theorem poleConst_pair_of_harmonic_congruence
    (n p a b : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hap : a < p) (hbp : b < p)
    (hab : a + b = p)
    (hH : Apery.VG p (Family.harmonic5 a - Family.harmonic5 b -
      1 / (a : ℚ)^5) 1) :
    Apery.VG p (Family.poleConst a - Family.poleConst b) 1 := by
  apply poleConst_pair_depth_of_congruences p a b (by omega) (by omega) hH
  · exact fourth_power_depth_of_complement p a b hab
  · simpa [Family.harmonic5, Apery.H5] using CustomHigh.harmonic_integral_below_prime p b hbp
  · exact reciprocal_correction_of_complement p a b (by omega) ha hb hap hbp hab

/-- The same harmonic congruence yields coefficientwise cancellation of
the full affine pole polynomials. -/
theorem poleValue_pair_of_harmonic_congruence
    (n p a b : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (hp : 3*n < p)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hap : a < p) (hbp : b < p)
    (hab : a + b = p)
    (hH : Apery.VG p (Family.harmonic5 a - Family.harmonic5 b -
      1 / (a : ℚ)^5) 1) :
    Apery.GV p (Apery.poleValue a - Apery.poleValue b) 1 := by
  have hs : Apery.VG p ((a : ℚ)^4 - (b : ℚ)^4) 1 := by
    have h := (fourth_power_depth_of_complement p a b hab).neg
    convert h using 1 <;> ring
  have hc := poleConst_pair_of_harmonic_congruence n p a b hn hp ha hb hap hbp hab hH
  have hpencil : Apery.GV p (Polynomial.C ((a : ℚ)^4 - (b : ℚ)^4) *
      Polynomial.X) 1 := by
    simpa using (Apery.GV.C hs).mul (Apery.GV.X (p := p))
  have ht := hpencil.add (Apery.GV.C hc)
  have he : Apery.poleValue a - Apery.poleValue b =
      Polynomial.C ((a : ℚ)^4 - (b : ℚ)^4) * Polynomial.X +
        Polynomial.C (Family.poleConst a - Family.poleConst b) := by
    rw [CustomHigh.poleValue_eq, CustomHigh.poleValue_eq]
    simp only [Polynomial.C_sub]
    ring
  rw [he]
  exact ht

end
end KTheta.Phase3High
