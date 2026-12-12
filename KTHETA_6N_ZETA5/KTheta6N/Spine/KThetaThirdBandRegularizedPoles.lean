import KTheta6N.Spine.KThetaHighHarmonicRegular
import KTheta6N.Spine.KThetaThirdBandGeometry

/-!
The actual polynomial-valued pole functional, with its single p-indexed
harmonic summand removed. Candidate code for external Lean 4.33.0; no local
Lean compilation or theorem audit. These lemmas do not establish ThirdBand.
-/

open Polynomial Finset
open scoped BigOperators
namespace KTheta.ThirdBandRegularizedPoles
noncomputable section

/-- The reciprocal correction at a nonzero high pole is a p-unit when the
pole is below twice p. -/
theorem reciprocal_integral_of_high_pole (p a : ℕ) [hpPrime : Fact p.Prime]
    (hp2 : 2 < p) (hpa : p < a) (ha2p : a < 2*p) :
    Apery.VG p (1 / (2 * (a : ℚ))) 0 := by
  have hp0 : 0 < p := hpPrime.out.pos
  have hnot2 : ¬ p ∣ 2 := by
    intro hdiv
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hdiv
    omega
  have hnota : ¬ p ∣ a :=
    HighHarmonicRegular.not_dvd_of_lt_twice p a hp0 (by omega) ha2p (by omega)
  have hnotDen : ¬ p ∣ 2*a := by
    intro hdiv
    rcases hpPrime.out.dvd_mul.mp hdiv with h | h
    · exact hnot2 h
    · exact hnota h
  have hval : padicValRat p ((2*a : ℕ) : ℚ) = 0 := by
    have hzero : padicValNat p (2*a) = 0 :=
      padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnotDen))
    simp only [padicValRat.of_nat, hzero, Nat.cast_zero]
  have hvalQ : (padicValRat p ((2*a : ℕ) : ℚ) : ℚ) ≤ 0 := by
    simpa only [hval, Int.cast_zero] using (le_refl (0 : ℚ))
  have hden : ((2*a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2*a ≠ 0)
  have h := Apery.VG.inv (p := p) hden hvalQ
  simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div, neg_zero] using h

/-- Remove precisely the exceptional harmonic summand. This statement is
coefficientwise and concerns the actual pole functional in the pencil. -/
theorem regularized_poleValue_integral (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (hpa : p < a) (ha2p : a < 2*p) :
    Apery.GV p (Apery.poleValue a + C ((a : ℚ)^4 / (p : ℚ)^5)) 0 := by
  have hreg := HighHarmonicRegular.harmonic_regular_part_integral p a (by omega) ha2p
  have ha4 : Apery.VG p ((a : ℚ)^4) 0 := by
    simpa using (Apery.VG.natCast (p := p) a).pow 4
  have hprod : Apery.VG p ((a : ℚ)^4 * (Apery.H5 a - 1/(p : ℚ)^5)) 0 := by
    simpa using ha4.mul hreg
  have hrec := reciprocal_integral_of_high_pole p a (by omega) hpa ha2p
  have hconst : Apery.VG p
      (-( (a : ℚ)^4 * (Apery.H5 a - 1/(p : ℚ)^5)) +
        1/(2*(a : ℚ)) - 1/4) 0 :=
    (hprod.neg.add hrec).sub (CustomHigh.quarter_integral n p hn hp)
  have he : Family.poleConst a + (a : ℚ)^4 / (p : ℚ)^5 =
      -((a : ℚ)^4 * (Apery.H5 a - 1/(p : ℚ)^5)) +
        1/(2*(a : ℚ)) - 1/4 := by
    rw [NormMiddle.poleConst_eq]
    ring
  have hslope : Apery.GV p (C ((a : ℚ)^4) * X) 0 := by
    simpa using (Apery.GV.C ha4).mul (Apery.GV.X (p := p))
  have hpole : Apery.poleValue a + C ((a : ℚ)^4 / (p : ℚ)^5) =
      C ((a : ℚ)^4) * X +
        C (Family.poleConst a + (a : ℚ)^4 / (p : ℚ)^5) := by
    rw [CustomHigh.poleValue_eq, Polynomial.C_add]
    ring
  rw [hpole, he]
  exact hslope.add (Apery.GV.C hconst)

/-- The exact regularization transports through an actual weighted pole
term, preserving any independently established residue-depth budget. -/
theorem regularized_weighted_poleTerm (n p a k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (hpa : p < a) (ha2p : a < 2*p)
    (r : ℚ) (hres : Apery.VG p (Family.residue n a) r) :
    Apery.GV p
      (TailPoleSum.poleTerm n a k +
        C ((Family.residue n a * Family.node a ^ k) * ((a : ℚ)^4 / (p : ℚ)^5))) r := by
  have hw : Apery.VG p (Family.residue n a * Family.node a ^ k) r := by
    simpa only [add_zero] using hres.mul (Phase5Tail.node_power_integral p a k)
  have h := Apery.GV.C_mul hw (regularized_poleValue_integral n p a hn hp hpa ha2p)
  have he : C (Family.residue n a * Family.node a ^ k) *
        (Apery.poleValue a + C ((a : ℚ)^4 / (p : ℚ)^5)) =
      TailPoleSum.poleTerm n a k +
        C ((Family.residue n a * Family.node a ^ k) * ((a : ℚ)^4 / (p : ℚ)^5)) := by
    simp only [TailPoleSum.poleTerm, mul_add, Polynomial.C_mul]
  simpa only [add_zero, he] using h

/-- In the third band every retained high pole lies in the regularization
range. -/
theorem third_band_regularized_poleValue (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p)
    (ha : a ∈ Family.poles n) (hpa : p < a) :
    Apery.GV p (Apery.poleValue a + C ((a : ℚ)^4 / (p : ℚ)^5)) 0 := by
  have ha' := Finset.mem_Icc.mp ha
  apply regularized_poleValue_integral n p a hn (by omega) hpa
  omega

/-- The entire third-band high-pole contribution, with each explicit
singular term removed, inherits any common residue-depth estimate. -/
theorem regularized_high_pole_sum (n p k : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (h16 : 16*n < 3*p) (r : ℚ)
    (hres : ∀ a ∈ (Family.poles n).filter (fun a => p < a),
      Apery.VG p (Family.residue n a) r) :
    Apery.GV p
      (∑ a ∈ (Family.poles n).filter (fun a => p < a),
        (TailPoleSum.poleTerm n a k +
          C ((Family.residue n a * Family.node a ^ k) *
            ((a : ℚ)^4 / (p : ℚ)^5)))) r := by
  apply Apery.GV.sum
  intro a ha
  have ha' := Finset.mem_filter.mp ha
  have hap := Finset.mem_Icc.mp ha'.1
  exact regularized_weighted_poleTerm n p a k hn (by omega) ha'.2
    (by omega) r (hres a ha)

end
end KTheta.ThirdBandRegularizedPoles
