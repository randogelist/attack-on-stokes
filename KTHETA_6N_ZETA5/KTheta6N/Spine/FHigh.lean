import KTheta6N.Spine.P2High
import KTheta6N.Spine.P4ProfileRaw

/-!
Candidate high-prime strip assembly guided by Appendix C of the builder
handoff. No local Lean execution or theorem-level audit has been performed.
The three determinant budgets and late-band pencil integrality are explicit
hypotheses: this module does not prove those substantial p-adic facts.
-/

open Filter
noncomputable section
namespace KTheta.HighFrontier

/-- The second-strip cluster-count budget before simplification. -/
def secondCost (n p : ℕ) : ℤ :=
  -7 * (8 * (n : ℤ) - (p : ℤ)) +
    5 * ((n : ℤ) + max 0 (9 * (n : ℤ) - 2 * (p : ℤ) + 1)) -
      1 - Normalization.Profile.highCorner n p

/-- Finite unprotected-class cost calculation, including four high poles.
The two-minor Vandermonde gain is represented by `t * (t - 1)`; this lemma
does not itself prove that the actual minors possess that divisibility. -/
theorem unprotected_cluster_cost (k u v : ℕ)
    (hk : 1 ≤ k) (hk4 : k ≤ 4) (hu : u ≤ k) (hv : v ≤ 2) :
    -((k : ℤ) + 6) * (u : ℤ) - ((k : ℤ) + 1) * (v : ℤ) +
      ((u : ℤ) + (v : ℤ)) * ((u : ℤ) + (v : ℤ) - 1) ≥
        -7 * (k : ℤ) := by
  have hu4 : u ≤ 4 := by omega
  interval_cases k <;> interval_cases u <;> interval_cases v <;> norm_num at *

/-- Finite protected-class cost calculation for up to three high poles and
one low pole. Entry depths and minor gains remain separate obligations. -/
theorem protected_cluster_cost (k u v : ℕ)
    (hk : 1 ≤ k) (hk3 : k ≤ 3) (hu : u ≤ k) (hv : v ≤ 1) :
    -((k : ℤ) + 1) * (u : ℤ) +
      ((u : ℤ) + (v : ℤ)) * ((u : ℤ) + (v : ℤ) - 1) ≥
        -2 * (k : ℤ) := by
  have hu3 : u ≤ 3 := by omega
  interval_cases k <;> interval_cases u <;> interval_cases v <;> norm_num at *

/-- The cluster-count expression is exactly the frozen second-strip bound,
including the endpoint correction and Bernoulli corner. -/
theorem highRaw_second_cost (n p : ℕ)
    (h4 : 4*n < p) (h16 : 3*p ≤ 16*n) :
    Normalization.Profile.highRaw n p = secondCost n p := by
  simp only [Normalization.Profile.highRaw, not_le_of_gt h4, h16,
    if_false, if_true, secondCost, Int.ofNat_eq_natCast]
  split_ifs <;> simp only [max_def] <;> split_ifs <;> omega

/-- The high-prime endpoint follows from the three explicit strip budgets
and integrality of the actual pencil entries above 8n. The latter may be
established by grouping complementary poles; it is not proved here. -/
theorem highCoefficients_of_strip_budgets
    (hfirst : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*n < p → p ≤ 4*n →
      Apery.GV p (Family.delta n)
        ((-7 * Normalization.Profile.highPoleCount n p +
          5 * Normalization.Profile.protectedHighPoleCount n p - 6 -
            Normalization.Profile.highCorner n p : ℤ) : ℚ))
    (hsecond : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 4*n < p →
      3*p ≤ 16*n → Apery.GV p (Family.delta n) (secondCost n p : ℚ))
    (hthird : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*p > 16*n →
      p ≤ 8*n → Apery.GV p (Family.delta n)
        ((-1 - 7*(8*(n : ℤ)-(p : ℤ)) +
          5*min (n : ℤ) (8*(n : ℤ)-(p : ℤ)) : ℤ) : ℚ))
    (hlate : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 8*n < p →
      ∀ i j, Apery.GV p (Family.pencil n i j) 0) :
    CustomChain.HighCoefficients := by
  apply P2High.high_coefficients_of_raw
  filter_upwards [hfirst, hsecond, hthird, hlate] with n hf hs ht hl
  intro p hp h3 h12
  by_cases h4 : p ≤ 4*n
  · have h := hf p hp h3 h4
    simpa only [Normalization.Profile.highRaw, h4, if_true] using h
  · have h4' : 4*n < p := by omega
    by_cases h16 : 3*p ≤ 16*n
    · have h := hs p hp h4' h16
      rw [highRaw_second_cost n p h4' h16]
      exact h
    · by_cases h8 : p ≤ 8*n
      · have h := ht p hp (by omega) h8
        simpa only [Normalization.Profile.highRaw, h4, h16, h8,
          if_false, if_true, Int.ofNat_eq_natCast] using h
      · letI : Fact p.Prime := ⟨hp⟩
        have h := P2High.delta_integral_of_pencil n p (hl p hp (by omega))
        simpa only [Normalization.Profile.highRaw, h4, h16, h8,
          if_false, Int.cast_zero] using h

end KTheta.HighFrontier
end
