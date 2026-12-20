import ODD_ZETA_SERIOUS_CANDIDATE_KGRH.Spine.Inputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Rat.Cast.Lemmas

set_option autoImplicit false
noncomputable section

namespace AttackOnZetaSeriousCandidateKGRH

/--
A rational additive phase is one whenever its reduced denominator divides
the integer frequency.
-/
theorem complex_exp_rat_phase_eq_one
    (r : ℚ) (m : ℕ) (hm : r.den ∣ m) :
    Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ)) = 1 := by
  obtain ⟨t, ht⟩ := hm
  have hden : (r.den : ℂ) ≠ 0 := by
    exact_mod_cast r.den_pos.ne'
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (m : ℂ) =
        ((r.num * t : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Rat.cast_def, ht]
    push_cast
    field_simp [hden]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- Rationality makes the KINGS phase exactly one on denominator multiples. -/
theorem kingsPhase_eq_one_of_rat
    (k n : ℕ) (r : ℚ)
    (hr : oddZeta k = (r : ℝ))
    (hq : r.den ∣ kingsPolynomial k n) :
    kingsPhase k n = 1 := by
  unfold kingsPhase
  rw [hr]
  simpa [kingsPolynomial, Complex.ofReal_ratCast] using
    complex_exp_rat_phase_eq_one r (kingsPolynomial k n) hq

/--
If the rational denominator divides L, then every nonzero prime weight in
the progression 1 mod L has trivial KINGS phase.
-/
theorem phase_one_on_progression
    (k L n : ℕ) (hL : 2 ≤ L) (r : ℚ)
    (hr : oddZeta k = (r : ℝ))
    (hqL : r.den ∣ L)
    (hclass : (n : ZMod L) = 1) :
    kingsPhase k n = 1 := by
  letI : NeZero L := ⟨by omega⟩
  have hmod : n ≡ 1 [MOD L] := by
    apply (ZMod.natCast_eq_natCast_iff n 1 L).mp
    simpa only [Nat.cast_one] using hclass
  have hLdiv : L ∣ n - 1 := hmod.symm.dvd'
  have hqdiv : r.den ∣ n - 1 := Nat.dvd_trans hqL hLdiv
  have hqQ : r.den ∣ kingsPolynomial k n :=
    dvd_mul_of_dvd_right hqdiv (n ^ (3 * k - 1))
  exact kingsPhase_eq_one_of_rat k n r hr hqQ

/--
On a rational odd-zeta value whose denominator divides L, the twisted
prime logarithmic-derivative L-series is exactly the untwisted positive
prime series on the real axis.
-/
theorem kingsPrimeSeries_eq_real_of_rat
    {k L : ℕ} (hL : 2 ≤ L) (r : ℚ)
    (hr : oddZeta k = (r : ℝ))
    (hqL : r.den ∣ L)
    (sigma : ℝ) :
    kingsPrimeSeries k L (sigma : ℂ) =
      Complex.ofReal (primeSeries L sigma) := by
  letI : NeZero L := ⟨by omega⟩
  unfold kingsPrimeSeries primeSeries
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  by_cases h : n.Prime ∧ (n : ZMod L) = 1
  · have hphase := phase_one_on_progression k L n hL r hr hqL h.2
    simp only [LSeries.term_of_ne_zero h.1.ne_zero, kingsPrimeCoeff, LSeries.logMul,
      kingsEulerCoeff, primeTerm, progressionPrimeWeight, if_pos h, hphase, mul_one,
      ArithmeticFunction.vonMangoldt_apply_prime h.1, Complex.ofReal_div,
      Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_cpow (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  · simp [LSeries.term_def, kingsPrimeCoeff, LSeries.logMul,
      kingsEulerCoeff, primeTerm, progressionPrimeWeight, h]

end AttackOnZetaSeriousCandidateKGRH
