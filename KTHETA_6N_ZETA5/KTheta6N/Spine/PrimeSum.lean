import KTheta6N.Spine.KThetaNormalizerClosure

/-!
Exact signed-prime-sum assembly for the frozen KTheta profile.

This is a source candidate, not a compiled theorem. The three band-rate
hypotheses below are deliberately explicit: this file does not establish
those analytic prime-number-theorem limits, the local p-adic valuation
bounds, or the archimedean rate. No new axiom or admission is introduced.
-/

namespace KTheta.CustomPrimeSum

open Filter
open scoped BigOperators

noncomputable section

/-- The exact prime support used by the frozen normalizer. -/
def primeSupport (n : ℕ) : Finset ℕ :=
  (Finset.range (12*n+1)).filter Nat.Prime

/-- Signed logarithmic contribution of one prime. -/
def term (n p : ℕ) : ℝ :=
  (Normalization.Profile.L n p : ℝ) * Real.log (p : ℝ)

def smallTerm (n p : ℕ) : ℝ :=
  if 108*p ≤ n then term n p else 0

def middleTerm (n p : ℕ) : ℝ :=
  if 108*p ≤ n then 0 else if p ≤ 3*n then term n p else 0

def highTerm (n p : ℕ) : ℝ :=
  if 108*p ≤ n then 0 else if p ≤ 3*n then 0 else term n p

def total (n : ℕ) : ℝ := ∑ p ∈ primeSupport n, term n p

def small (n : ℕ) : ℝ := ∑ p ∈ primeSupport n, smallTerm n p

def middle (n : ℕ) : ℝ := ∑ p ∈ primeSupport n, middleTerm n p

def high (n : ℕ) : ℝ := ∑ p ∈ primeSupport n, highTerm n p

/-- Exact disjoint decomposition; it is valid for every n, even before the
profile's eventual threshold. -/
theorem term_eq_bands (n p : ℕ) :
    term n p = smallTerm n p + middleTerm n p + highTerm n p := by
  unfold smallTerm middleTerm highTerm
  split_ifs <;> simp

theorem total_eq_bands (n : ℕ) :
    total n = small n + middle n + high n := by
  unfold total small middle high
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  exact term_eq_bands n p

/-- On the frozen small band the signed term uses the advertised small
interpolation exponent once the profile threshold has been reached. -/
theorem smallTerm_eq (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n) (hp : 108*p ≤ n) :
    smallTerm n p =
      (Normalization.Profile.Lsmall n p : ℝ) * Real.log (p : ℝ) := by
  have hn' : ¬ n < Normalization.Profile.localThreshold := Nat.not_lt_of_ge hn
  simp [smallTerm, term, Normalization.Profile.L, hn', hp]

/-- The exact middle term uses the explicit cutoff deficit profile. -/
theorem middleTerm_eq (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n)
    (hs : ¬ 108*p ≤ n) (hm : p ≤ 3*n) :
    middleTerm n p =
      (Normalization.Profile.Lmiddle n p : ℝ) * Real.log (p : ℝ) := by
  have hn' : ¬ n < Normalization.Profile.localThreshold := Nat.not_lt_of_ge hn
  simp [middleTerm, term, Normalization.Profile.L, hn', hs, hm]

/-- The high term uses the high-prime exponent on the stated range. -/
theorem highTerm_eq (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n)
    (hs : ¬ 108*p ≤ n) (hm : ¬ p ≤ 3*n) (hh : p ≤ 12*n) :
    highTerm n p =
      (Normalization.Profile.Lhigh n p : ℝ) * Real.log (p : ℝ) := by
  have hn' : ¬ n < Normalization.Profile.localThreshold := Nat.not_lt_of_ge hn
  simp [highTerm, term, Normalization.Profile.L, hn', hs, hm, hh]

/-- The finite prime product contains no profile exponent beyond 12n. This
is a property of the definition, not the distinct coefficient-integrality
claim outside its support. -/
theorem profile_eq_zero_above_support (n p : ℕ) (hp : 12*n < p) :
    Normalization.Profile.L n p = 0 := by
  have hs : ¬ 108*p ≤ n := by omega
  have hm : ¬ p ≤ 3*n := by omega
  have hh : ¬ p ≤ 12*n := by omega
  simp [Normalization.Profile.L, hs, hm, hh]

/-- The exact combined rate follows from the three displayed band rates.
This theorem does not prove any of those three rates. -/
theorem rate_of_band_rates
    (hs : RateLower small (-(1/3 : ℝ)))
    (hm : RateLower middle (-(86421/50000 : ℝ)))
    (hh : RateLower high (-(145/4 : ℝ))) :
    RateLower total (-(5746763/150000 : ℝ)) := by
  intro ε hε
  have hε3 : 0 < ε/3 := by positivity
  filter_upwards [hs (ε/3) hε3, hm (ε/3) hε3, hh (ε/3) hε3] with n hsn hmn hhn
  rw [total_eq_bands]
  nlinarith only [hsn, hmn, hhn]

/-- Deterministic root assembly. All five mathematical inputs remain
explicit: local bounds, the archimedean rate and the three band rates. -/
theorem irrational_actual_of_band_rates
    (hlocal : ∀ᶠ n : ℕ in atTop,
      Normalization.LocalBounds (Family.F n) (Finset.range (12*n+1))
        (Normalization.Profile.L n))
    (harch : RateUpper (fun n : ℕ => Real.log (rawValue n)) (-(976/25 : ℝ)))
    (hs : RateLower small (-(1/3 : ℝ)))
    (hm : RateLower middle (-(86421/50000 : ℝ)))
    (hh : RateLower high (-(145/4 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re := by
  apply Normalizer.irrational_actual_of_explicit_profile hlocal harch
  change RateLower total (-(5746763/150000 : ℝ))
  exact rate_of_band_rates hs hm hh

end
end KTheta.CustomPrimeSum
