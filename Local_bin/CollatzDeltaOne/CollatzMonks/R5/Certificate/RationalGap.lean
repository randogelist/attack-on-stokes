import AnnihilatorPNT.Spine.BernoulliPNT

/-! The rational branch of the prime-root Bernoulli test away from zero. -/

namespace CollatzMonks.R5.Certificate

open AnnihilatorPNT
set_option autoImplicit false

private theorem small_den_card (d : ℕ) (hl : 2 ≤ d) (hu : d < 6) :
    d.primeFactors.card = 1 := by
  interval_cases d
  · rw [Nat.prime_two.primeFactors, Finset.card_singleton]
  · rw [Nat.prime_three.primeFactors, Finset.card_singleton]
  · rw [show (4 : ℕ) = 2^2 by decide,
      Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) Nat.prime_two,
      Finset.card_singleton]
  · rw [(by decide : Nat.Prime 5).primeFactors, Finset.card_singleton]

/-- Denominators 2 through 5 give a negative slope. From 6 onward the
product of the distinct prime divisors is at most the denominator. -/
theorem rational_gap_sharp (q : ℚ) (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1 / 2) :
    rationalSlope q ≤ 1 / 36 := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hp hu
  have hn : (0 : ℝ) < q.num := by
    simpa only [zero_mul] using (lt_div_iff₀ hd).mp hp
  have hi : 0 < q.num := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ q.num := by exact_mod_cast (show 1 ≤ q.num by omega)
  have h2 : (2 : ℝ) ≤ q.den := by linarith only [h1, (div_le_iff₀ hd).mp hu]
  have hprod : 0 ≤ ∏ p ∈ q.den.primeFactors, (p : ℝ) :=
    Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
  unfold rationalSlope
  apply (div_le_iff₀ (by positivity : 0 < 6 * (q.den : ℝ)^2)).mpr
  rcases lt_or_ge q.den 6 with hs | hb
  · rw [small_den_card q.den (by exact_mod_cast h2) hs, pow_one, neg_one_mul]
    exact (neg_nonpos.mpr hprod).trans (by positivity)
  · have hb' : (6 : ℝ) ≤ q.den := by exact_mod_cast hb
    have hrad : (∏ p ∈ q.den.primeFactors, (p : ℝ)) ≤ (q.den : ℝ) := by
      rw [← Nat.cast_prod (fun p : ℕ => p)]
      exact Nat.cast_le.mpr (Nat.le_of_dvd q.den_pos (Nat.prod_primeFactors_dvd q.den))
    have hsign : (-1 : ℝ)^q.den.primeFactors.card ≤ 1 :=
      (le_abs_self _).trans_eq (abs_neg_one_pow _)
    refine (mul_le_of_le_one_left hprod hsign).trans (hrad.trans ?_)
    nlinarith only [mul_le_mul_of_nonneg_right hb' hd.le]

theorem rational_gap (q : ℚ) (hp : 0 < (q : ℝ)) (hu : (q : ℝ) ≤ 1 / 2) :
    rationalSlope q < 1 / 12 :=
  (rational_gap_sharp q hp hu).trans_lt (by norm_num)

end CollatzMonks.R5.Certificate
