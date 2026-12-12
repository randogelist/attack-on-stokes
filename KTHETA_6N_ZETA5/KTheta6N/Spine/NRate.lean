import KTheta6N.Spine.FRate
import KTheta6N.Spine.P3MidRate

/-!
Candidate semantic bridge for the corrected middle-prime rate. The exact
profile below uses the negative factorial contribution -60 floor(x). This
file does not claim that the frozen prime sum converges to this integral,
nor that the executable rational certificate has been connected to it.
Both missing statements are explicit hypotheses of the endpoint. No Lean
compiler or theorem-level axiom audit has checked this file.
-/

open Filter Topology MeasureTheory
namespace KTheta.NextProof.Rate
noncomputable section

/-- Ordinary residue-class count in the continuum profile. -/
def ordinaryCount (x u : ℝ) : ℤ :=
  1 + (⌊x-u⌋ : ℤ) + (⌊x+u⌋ : ℤ)

def level (x : ℝ) : ℤ := (⌊18*x⌋ : ℤ) - 1

def progressionDeficit (d : ℤ) : ℤ :=
  let q : ℤ := max 0 ((d+1)/2)
  q*d - q*(q-1)

def ordinaryDeficit (x u : ℝ) : ℤ :=
  progressionDeficit (level x - 5*ordinaryCount x u + ordinaryCount (8*x) u)

def deficitIntegral (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(1/2 : ℝ), (ordinaryDeficit x u : ℝ)

def quotientIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(6 : ℝ), ((⌊2*x*t⌋ : ℤ) : ℝ)

/-- The actual proposed continuum profile, with the corrected -60 term. -/
def profile (x : ℝ) : ℝ :=
  12*((⌊8*x⌋ : ℤ) : ℝ) - 60*((⌊x⌋ : ℤ) : ℝ) -
    2*quotientIntegral x + 6*(level x : ℝ) - deficitIntegral x/x - 24

def profileRate : ℝ :=
  ∫ x in (1/3 : ℝ)..(108 : ℝ), profile x / x^2

def scaledMiddle (n : ℕ) : ℝ :=
  CustomPrimeSum.middle n / (n : ℝ)^2

/-- This proves only the literal rational comparison. The connection of the
integer verifier's output to `profileRate` remains a separate hypothesis. -/
theorem certificate_literal_margin :
    (-(1726166494686 : ℝ)/(10^12 : ℝ)) > -(86421/50000 : ℝ) + 1/500 := by
  norm_num

/-- A genuine limit of the normalized actual middle sum implies the exact
required one-sided rate whenever its limit dominates the requested rate. -/
theorem middle_rate_of_scaled_limit (R : ℝ)
    (hlimit : Tendsto scaledMiddle atTop (𝓝 R))
    (hR : -(86421/50000 : ℝ) ≤ R) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  intro ε hε
  have hlt : (-(86421/50000 : ℝ)) - ε < R := by linarith
  have hevent : ∀ᶠ n : ℕ in atTop,
      (-(86421/50000 : ℝ)) - ε < scaledMiddle n :=
    (tendsto_order.1 hlimit).1 _ hlt
  filter_upwards [hevent, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsq : (0 : ℝ) < (n : ℝ)^2 := sq_pos_of_pos hnpos
  have hdiv : (-(86421/50000 : ℝ) - ε) <
      CustomPrimeSum.middle n / (n : ℝ)^2 := by simpa [scaledMiddle] using hn
  exact le_of_lt ((lt_div_iff₀ hsq).1 hdiv)

/-- The precise remaining analytical links: convergence to this profile
and a certified real lower bound for its integral. -/
theorem middle_rate_of_corrected_profile
    (hlimit : Tendsto scaledMiddle atTop (𝓝 profileRate))
    (hcertificate : -(1726166494686 : ℝ)/(10^12 : ℝ) ≤ profileRate) :
    RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)) := by
  apply middle_rate_of_scaled_limit profileRate hlimit
  have hh := certificate_literal_margin
  linarith

end
end KTheta.NextProof.Rate
