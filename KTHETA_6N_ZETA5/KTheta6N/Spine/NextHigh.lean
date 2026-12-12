import KTheta6N.Spine.High
import KTheta6N.Spine.Apery_Arith_DirectBound

/-!
# High-prime pole-value bounds for the actual KTheta family

This module is a *candidate*, not an externally compiled or audited result.
It attempts an unconditional local ingredient from the paper's high-prime
argument: every actual pole index `1 ≤ a ≤ 8n` has a pole functional with
coefficient valuations at least -5 when `n ≥ 2` and `p > 3n`. The statement
is about the full polynomial-valued pole functional, not only its value at
zeta(5).

No determinant coefficient bound, isolated-pair cancellation, normalizer
local bound, or high-prime sum is established here. No added axiom,
admission, or local Lean execution is used. The subsequent Windows compiler
and axiom audit must establish the exact final status.
-/

open Polynomial

namespace KTheta.CustomHigh

noncomputable section

/-- Every positive actual pole index is below p² in the high-prime regime. -/
theorem pole_index_lt_square (n p a : ℕ)
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ≤ 8*n) : a < p^2 := by
  have hsep := Normalization.Profile.frozen_high_square_separation n p hn hp
  omega

/-- The generalized fifth harmonic number at every KTheta pole costs at
most five p-adic powers in the high-prime regime. -/
theorem harmonic_at_pole (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : a ≤ 8*n) :
    Apery.VG p (Family.harmonic5 a) (-5) := by
  change Apery.VG p (Apery.H5 a) (-5)
  exact Apery.VG_H5 (pole_index_lt_square n p a hn hp ha)

/-- The denominator `2a` costs at most one p-adic power: the point is
`2a ≤ 16n < p²`, established by the audited high-range size lemma. -/
theorem reciprocal_at_pole (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : 1 ≤ a) (ha8 : a ≤ 8*n) :
    Apery.VG p (1 / (2 * (a : ℚ))) (-1) := by
  have hsep := Normalization.Profile.frozen_high_square_separation n p hn hp
  have hlt : 2*a < p^2 := by omega
  have hpos : 0 < 2*a := by omega
  have hnotNat : ¬ p^2 ∣ 2*a := by
    intro hdiv
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  have hnotInt : ¬ (p : ℤ)^2 ∣ ((2*a : ℕ) : ℤ) := by
    exact_mod_cast hnotNat
  have hval := Apery.padicValRat_int_le_one (p := p) hnotInt
  have hvalNat : padicValRat p ((2*a : ℕ) : ℚ) ≤ 1 := by
    simpa only [Int.cast_natCast] using hval
  have hvalQ : (padicValRat p ((2*a : ℕ) : ℚ) : ℚ) ≤ 1 := by
    exact_mod_cast hvalNat
  have hden : ((2*a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have h := Apery.VG.inv (p := p) hden hvalQ
  simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div] using h

/-- The constant `1/4` is p-integral throughout the high-prime band. -/
theorem quarter_integral (n p : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) : Apery.VG p (1/4 : ℚ) 0 := by
  have hnotNat : ¬ p ∣ 4 := by
    intro hdiv
    have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num : 0 < 4) hdiv
    omega
  have hnotInt : ¬ (p : ℤ) ∣ (4 : ℤ) := by exact_mod_cast hnotNat
  have hval : padicValRat p (4 : ℚ) = 0 := by
    simpa using Apery.padicValRat_int_eq_zero (p := p) hnotInt
  have hvalQ : (padicValRat p (4 : ℚ) : ℚ) ≤ 0 := by simp [hval]
  have h := Apery.VG.inv (p := p) (by norm_num : (4 : ℚ) ≠ 0) hvalQ
  simpa only [one_div, neg_zero] using h

/-- Exact decomposition of the actual polynomial-valued pole functional. -/
theorem poleValue_eq (a : ℕ) :
    Apery.poleValue a = C ((a : ℚ)^4) * X + C (Family.poleConst a) := by
  unfold Apery.poleValue Family.poleConst
  change C ((a : ℚ)^4) * (X - C (Apery.H5 a)) - C (1/4 : ℚ) +
    C (1/(2*(a : ℚ))) =
    C ((a : ℚ)^4) * X + C (-((a : ℚ)^4 * Apery.H5 a) +
      1/(2*(a : ℚ)) - 1/4)
  simp only [C_sub, C_add, C_mul, C_neg]
  ring

/-- The concrete affine pole value has Gauss valuation at least -5. This
bound includes poles divisible by p; the stronger zero-class -1 bound is a
separate open ingredient. -/
theorem poleValue_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : 1 ≤ a) (ha8 : a ≤ 8*n) :
    Apery.GV p (Apery.poleValue a) (-5) := by
  have hH : Apery.VG p (Apery.H5 a) (-5) := by
    simpa [Family.harmonic5, Apery.H5] using harmonic_at_pole n p a hn hp ha8
  have hnat : Apery.VG p (a : ℚ) 0 := Apery.VG.natCast a
  have ha4 : Apery.VG p ((a : ℚ)^4) 0 := by
    simpa using hnat.pow 4
  have hprod : Apery.VG p ((a : ℚ)^4 * Apery.H5 a) (-5) := by
    simpa using ha4.mul hH
  have hrec : Apery.VG p (1 / (2 * (a : ℚ))) (-5) :=
    (reciprocal_at_pole n p a hn hp ha ha8).mono (by norm_num)
  have hquarter : Apery.VG p (1/4 : ℚ) (-5) :=
    (quarter_integral n p hn hp).mono (by norm_num)
  have hconst : Apery.VG p (Family.poleConst a) (-5) := by
    unfold Family.poleConst
    change Apery.VG p (-( (a : ℚ)^4 * Apery.H5 a) +
      1/(2*(a : ℚ)) - 1/4) (-5)
    exact (hprod.neg.add hrec).sub hquarter
  have hslope : Apery.GV p (C ((a : ℚ)^4) * X) (-5) := by
    have h := (Apery.GV.C ha4).mul (Apery.GV.X (p := p))
    exact h.mono (by norm_num)
  rw [poleValue_eq]
  exact hslope.add (Apery.GV.C hconst)

/-- The four powers of the pole index improve the harmonic contribution
when p divides a. Thus the actual zero-class pole value costs at most one
power of p, with no additional coefficient assumption. -/
theorem zeroClass_poleValue_depth (n p a : ℕ) [Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : 1 ≤ a) (ha8 : a ≤ 8*n)
    (hdiv : p ∣ a) : Apery.GV p (Apery.poleValue a) (-1) := by
  have hdivInt : (p : ℤ) ∣ (a : ℤ) := by exact_mod_cast hdiv
  have hpole : Apery.VG p (a : ℚ) 1 := by
    simpa only [Int.cast_natCast] using Apery.VG_int_one (p := p) hdivInt
  have ha4 : Apery.VG p ((a : ℚ)^4) 4 := by
    simpa using hpole.pow 4
  have hH : Apery.VG p (Apery.H5 a) (-5) := by
    simpa [Family.harmonic5, Apery.H5] using harmonic_at_pole n p a hn hp ha8
  have hprod : Apery.VG p ((a : ℚ)^4 * Apery.H5 a) (-1) := by
    have h := ha4.mul hH
    have hdepth : (4 : ℚ) + (-5) = -1 := by norm_num
    rw [hdepth] at h
    exact h
  have hrec := reciprocal_at_pole n p a hn hp ha ha8
  have hquarter : Apery.VG p (1/4 : ℚ) (-1) :=
    (quarter_integral n p hn hp).mono (by norm_num)
  have hconst : Apery.VG p (Family.poleConst a) (-1) := by
    unfold Family.poleConst
    change Apery.VG p (-((a : ℚ)^4 * Apery.H5 a) +
      1/(2*(a : ℚ)) - 1/4) (-1)
    exact (hprod.neg.add hrec).sub hquarter
  have hslope : Apery.GV p (C ((a : ℚ)^4) * X) (-1) := by
    have h := (Apery.GV.C ha4).mul (Apery.GV.X (p := p))
    exact h.mono (by norm_num)
  rw [poleValue_eq]
  exact hslope.add (Apery.GV.C hconst)

/-- All terms of H5(a) are p-integral when a is strictly less than p. -/
theorem harmonic_integral_below_prime (p a : ℕ) [Fact p.Prime]
    (ha : a < p) : Apery.VG p (Apery.H5 a) 0 := by
  unfold Apery.H5
  apply Apery.VG.sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjp : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 ha
  have hnot : ¬ p ∣ j := by
    intro hdiv
    have hle := Nat.le_of_dvd (by omega : 0 < j) hdiv
    omega
  have hval : padicValRat p (j : ℚ) = 0 := by
    have hzero : padicValNat p j = 0 :=
      padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hnot))
    simp only [padicValRat.of_nat, hzero, Nat.cast_zero]
  have hvalQ : (padicValRat p (j : ℚ) : ℚ) ≤ 0 := by simp [hval]
  have hne : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have hinv : Apery.VG p ((j : ℚ)⁻¹) 0 := by
    simpa using Apery.VG.inv (p := p) hne hvalQ
  have hpow := hinv.pow 5
  simpa only [one_div, inv_pow, mul_zero] using hpow

/-- A low pole (a<p) has a coefficientwise p-integral pole functional.
This is the low-node half of the high-prime paper estimate; the cancellation
of two low poles in a class remains a separate formal goal. -/
theorem lowPole_integral (n p a : ℕ) [hpPrime : Fact p.Prime]
    (hn : 2 ≤ n) (hp : 3*n < p) (ha : 1 ≤ a) (hap : a < p) :
    Apery.GV p (Apery.poleValue a) 0 := by
  have hnot2 : ¬ p ∣ 2 := by
    intro hdiv
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hdiv
    omega
  have hnota : ¬ p ∣ a := by
    intro hdiv
    have hle := Nat.le_of_dvd (by omega : 0 < a) hdiv
    omega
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
  have hrec : Apery.VG p (1/(2*(a : ℚ))) 0 := by
    have h := Apery.VG.inv (p := p) hden hvalQ
    simpa only [Nat.cast_mul, Nat.cast_ofNat, one_div, neg_zero] using h
  have hH := harmonic_integral_below_prime p a hap
  have hnat : Apery.VG p (a : ℚ) 0 := Apery.VG.natCast a
  have ha4 : Apery.VG p ((a : ℚ)^4) 0 := by simpa using hnat.pow 4
  have hprod : Apery.VG p ((a : ℚ)^4 * Apery.H5 a) 0 := by
    simpa using ha4.mul hH
  have hconst : Apery.VG p (Family.poleConst a) 0 := by
    unfold Family.poleConst
    change Apery.VG p (-((a : ℚ)^4 * Apery.H5 a) +
      1/(2*(a : ℚ)) - 1/4) 0
    exact (hprod.neg.add hrec).sub (quarter_integral n p hn hp)
  have hslope : Apery.GV p (C ((a : ℚ)^4) * X) 0 := by
    simpa using (Apery.GV.C ha4).mul (Apery.GV.X (p := p))
  rw [poleValue_eq]
  exact hslope.add (Apery.GV.C hconst)

end
end KTheta.CustomHigh
