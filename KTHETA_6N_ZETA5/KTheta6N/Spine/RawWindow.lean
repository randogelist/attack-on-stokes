import KTheta6N.Spine.Sharp
import KTheta6N.Spine.Normalized

/-!
For the same multiplier, a failure of integrality eventually has a finite
witness on the raw determinant in the strict band 3n < p ≤ 8n.
The witness tests the whole determinant coefficient after cancellation.
The grouped sufficient bounds are not assumed here.
-/
open KTheta Filter Topology
namespace KTheta6N

/-- Only nonzero coefficients have a finite valuation. All indices
and primes in this test are bounded at the given n. -/
def BadPrimeAt (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3*n < p ∧ p ≤ 8*n ∧
    ∃ i : ℕ, i ≤ 6*n ∧ (Family.delta n).coeff i ≠ 0 ∧
      padicValRat p ((Family.delta n).coeff i) < highOffset n p

/-- Remove the factorial scale in both directions, including zeros. -/
theorem scaled_iff_raw {n p : ℕ} (ht : Normalization.Profile.localThreshold ≤ n)
    (hp : p.Prime) (h3 : 3*n < p) (h12 : p ≤ 12*n) (i : ℕ) :
    ((Family.F n).coeff i = 0 ∨
      Normalization.Profile.L n p ≤ padicValRat p ((Family.F n).coeff i)) ↔
    ((Family.delta n).coeff i = 0 ∨
      highOffset n p ≤ padicValRat p ((Family.delta n).coeff i)) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [L_eq_compact_high ht h3 h12, Family.F, Polynomial.coeff_C_mul]
  by_cases hz : (Family.delta n).coeff i = 0
  · simp [hz]
  have hs : Family.scale n ≠ 0 := (Family.scale_pos n).ne'
  rw [or_iff_right (mul_ne_zero hs hz), or_iff_right hz,
      padicValRat.mul hs hz, NextMiddle.sigma_eq_scale_valuation n p] <;> omega

/-- Above 8n the raw determinant is already p-integral. Above degree
6n every coefficient is zero. Neither range can supply an obstruction. -/
theorem highAt_iff_no_bad {n : ℕ} (ht : Normalization.Profile.localThreshold ≤ n)
    (hn : 2 ≤ n) : HighAt n ↔ ¬ BadPrimeAt n := by
  constructor
  · intro h bad
    obtain ⟨p, hp, h3, h8, i, _, hne, hlt⟩ := bad
    have h12 : p ≤ 12*n := by omega
    have hraw := (scaled_iff_raw ht hp h3 h12 i).mp (h p hp h3 h12 i)
    exact (not_lt_of_ge (hraw.resolve_left hne)) hlt
  · intro h p hp h3 h12 i
    apply (scaled_iff_raw ht hp h3 h12 i).mpr
    by_cases hz : (Family.delta n).coeff i = 0
    · exact Or.inl hz
    right
    by_cases h8 : p ≤ 8*n
    · have hi : i ≤ 6*n := by
        by_contra hgt
        exact hz (Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Family.delta_natDegree_le n).trans_lt (lt_of_not_ge hgt)))
      exact le_of_not_gt (fun hlt => h ⟨p, hp, h3, h8, i, hi, hz, hlt⟩)
    · letI : Fact p.Prime := ⟨hp⟩
      have hv := NextThree.HighPairs.delta_integral n p hn (lt_of_not_ge h8) i
      have hv' : (0 : ℚ) ≤ (padicValRat p ((Family.delta n).coeff i) : ℚ) :=
        hv.resolve_left hz
      rw [highOffset, if_neg h8]
      exact_mod_cast hv'

/-- The full integer lift is eventually equivalent to absence of the
bounded raw-coefficient witness at that exact index. -/
theorem integerLift_iff_no_bad :
    ∀ᶠ n : ℕ in atTop, IntegerLiftAt n ↔ ¬ BadPrimeAt n := by
  filter_upwards [integerLift_iff_highAt, eventually_ge_atTop (2 : ℕ),
    eventually_ge_atTop Normalization.Profile.localThreshold] with n he hn ht
  exact he.trans (highAt_iff_no_bad ht hn)

/-- The value of the rational polynomial at ξ is real. It is defined
even at indices for which an integral lift has not been proved. -/
def SignedLimit : Prop :=
  Tendsto (fun n : ℕ => signedValue n ^ (1 / (6 * (n : ℝ)))) atTop (𝓝 0)

/-- Under the signed limit, rationality would force a violating prime at
every sufficiently large index. The prime and coefficient can vary. -/
theorem eventually_bad_of_rational (hlim : SignedLimit) (q : ℚ) (hq : xi = (q : ℝ)) :
    ∀ᶠ n : ℕ in atTop, BadPrimeAt n := by
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hx : (q.den : ℝ) * xi = (q.num : ℝ) := by
    rw [hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd.ne']
  have hc : Tendsto (fun _ : ℕ => (q.den : ℝ)) atTop (𝓝 (q.den : ℝ)) :=
    tendsto_const_nhds
  unfold SignedLimit at hlim
  have hlt := (tendsto_order.1 (hc.mul hlim)).2 1 (by simp)
  filter_upwards [hlt, integerLift_iff_no_bad, eventually_gt_atTop (0 : ℕ)]
    with n hsmall he hn
  by_contra hgood
  obtain ⟨P, hP⟩ := he.mpr hgood
  obtain ⟨hdeg, heval⟩ := degree_eval_of_lift (n := n) (q := P) hP
  have hpos : 0 < P.eval₂ (Int.castRingHom ℝ) xi := by
    rw [heval]
    exact signedValue_pos n
  have hb := denominator_barrier P (D := 6*n) (by omega) hdeg hpos q.den_pos hx
  rw [heval, Nat.cast_mul, Nat.cast_ofNat] at hb
  exact (not_lt_of_ge hb) hsmall

theorem irrational_of_cofinal_raw (hlim : SignedLimit)
    (hgood : ∀ N : ℕ, ∃ n ≥ N, ¬ BadPrimeAt n) :
    Irrational (riemannZeta (5 : ℂ)).re := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_bad_of_rational hlim q hq)
  obtain ⟨n, hn, hclean⟩ := hgood N
  exact hclean (hN n hn)

theorem signedLimit_of_rates
    (hm : RateLower CustomPrimeSum.middle (-(1727/1000 : ℝ)))
    (ha : RateUpper (fun n => Real.log (rawValue n)) (-(24689/625 : ℝ))) :
    SignedLimit := by
  apply normalized_limit_of_quadratic signedValue
  filter_upwards [signedSmall hm ha] with n hn
  exact ⟨signedValue_pos n, hn⟩

end KTheta6N

#print axioms KTheta6N.integerLift_iff_no_bad
#print axioms KTheta6N.eventually_bad_of_rational
#print axioms KTheta6N.irrational_of_cofinal_raw
