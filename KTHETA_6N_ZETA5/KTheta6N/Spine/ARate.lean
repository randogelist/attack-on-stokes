import KTheta6N.Spine.NRate

/-!
Candidate reduction for the actual frozen middle-prime rate.  The pointwise
uniform approximation, convergence of the model prime sum, and the certified
integral comparison remain explicit hypotheses.  No Lean execution or axiom
audit has been performed for this file.
-/

open Filter Topology
namespace KTheta.Advance.Rate
noncomputable section

/-- The continuum profile sampled at an actual prime, with the required
linear factor in n. -/
def sampledProfile (n p : ℕ) : ℝ :=
  (n : ℝ) * NextProof.Rate.profile ((n : ℝ) / (p : ℝ))

def scaledWeightedProfile (n : ℕ) : ℝ :=
  P3MidRate.weightedProfile sampledProfile n / (n : ℝ)^2

/-- An absolute uniform pointwise error implies the one-sided comparison
required by the audited finite prime-mass transfer. -/
theorem profileComparison_of_absolute_error (C : ℝ)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ p ∈ CustomPrimeSum.primeSupport n,
      ¬ 108*p ≤ n → p ≤ 3*n →
      |(Normalization.Profile.L n p : ℝ) - sampledProfile n p| ≤ C) :
    P3MidRate.ProfileComparison sampledProfile C := by
  filter_upwards [hlocal] with n hn
  intro p hp hs hm
  have h := (abs_le.mp (hn p hp hs hm)).1
  linarith

/-- Convergence of the model weighted prime sum implies its lower rate.
The actual prime sum is not substituted for the model here. -/
theorem weightedProfile_rate_of_limit (R : ℝ)
    (hlimit : Tendsto scaledWeightedProfile atTop (𝓝 R))
    (hR : -(86421/50000 : ℝ) ≤ R) :
    RateLower (P3MidRate.weightedProfile sampledProfile)
      (-(86421/50000 : ℝ)) := by
  intro ε hε
  have hlt : (-(86421/50000 : ℝ)) - ε < R := by linarith
  have hevent : ∀ᶠ n : ℕ in atTop,
      (-(86421/50000 : ℝ)) - ε < scaledWeightedProfile n :=
    (tendsto_order.1 hlimit).1 _ hlt
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : (0 : ℝ) < (n : ℝ)^2 := sq_pos_of_pos hnpos
  have hdiv : (-(86421/50000 : ℝ) - ε) <
      P3MidRate.weightedProfile sampledProfile n / (n : ℝ)^2 := by
    simpa [scaledWeightedProfile] using hn
  exact le_of_lt ((lt_div_iff₀ hsq).1 hdiv)

/-- Reduction to the continuum model. The existing audited PNT prime-mass
bound absorbs the explicit uniform error; three substantive hypotheses remain:
the pointwise approximation, the model prime-sum limit, and the real
certificate bound. -/
theorem middle_rate_of_sampled_profile (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ᶠ n : ℕ in atTop, ∀ p ∈ CustomPrimeSum.primeSupport n,
      ¬ 108*p ≤ n → p ≤ 3*n →
      |(Normalization.Profile.L n p : ℝ) - sampledProfile n p| ≤ C)
    (hlimit : Tendsto scaledWeightedProfile atTop (𝓝 NextProof.Rate.profileRate))
    (hcertificate : -(1726166494686 : ℝ)/(10^12 : ℝ) ≤ NextProof.Rate.profileRate) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  apply P3MidRate.middle_rate_of_profile sampledProfile C hC
  · apply weightedProfile_rate_of_limit NextProof.Rate.profileRate hlimit
    have hmargin := NextProof.Rate.certificate_literal_margin
    linarith
  · exact profileComparison_of_absolute_error C hlocal

end
end KTheta.Advance.Rate
