import OZDI_asym.LogarithmicDensity.Projection

/-!
# Lower logarithmic density of numerical transcendence

Optional target +OZDI_asym.LogarithmicDensity:leanArts.
The projection and positive-density inputs are explicit hypotheses.
The indices j = 1, 2, ... correspond to ζ(5), ζ(7), ... .
-/

noncomputable section

namespace Secondgen.Admission

open Filter OZDIAsym.LogarithmicDensity

/-- Identify the indicator definition with the harmonic sum over the
transcendental positions counted in the numerical-density module. -/
theorem OZDI_LOGARITHMIC_DENSITY_sites :
    logLower good = liminf (fun N : ℕ =>
      (∑ j ∈ OZDIAsym.NumericalDensity.sites N, (1 : ℝ) / j) / Real.log N) atTop := by
  classical
  have he (N : ℕ) : mean (weight good) N =
      (∑ j ∈ OZDIAsym.NumericalDensity.sites N, (1 : ℝ) / j) / Real.log N := by
    unfold mean OZDIAsym.NumericalDensity.sites
    rw [Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ)) <;>
      simp [weight, good, hj]
  unfold logLower
  rw [funext he]

/-- The lower harmonic mean of the positive savings is a lower bound
for the lower logarithmic density of transcendental odd-zeta values. -/
theorem OZDI_LOGARITHMIC_DENSITY {J : ℕ → ℝ} (h : ProjectionBound J) :
    liminf (mean (saving J)) atTop ≤
      logLower (fun j => Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))) := by
  apply lower_transfer (weight_nonneg good) (weight_le good) (saving_prefix h)
  intro y hy
  exact eventually_lt_of_lt_liminf hy
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (mean_nonneg (saving_nonneg J))))

/-- It suffices to attain at least half the saving on a set of scales
with lower logarithmic density at least ρ. -/
theorem OZDI_LOGARITHMIC_DENSITY_half {J : ℕ → ℝ} {ρ : ℝ}
    (h : ProjectionBound J) (hs : ρ ≤ logLower (halfSites J)) :
    ρ / 2 ≤ logLower (fun j => Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))) := by
  apply lower_transfer (weight_nonneg good) (weight_le good) (saving_prefix h)
  intro y hy
  have hlt : 2 * y < liminf (mean (weight (halfSites J))) atTop :=
    lt_of_lt_of_le (by linarith only [hy] : 2 * y < ρ) hs
  have hb : IsBoundedUnder (· ≥ ·) atTop (mean (weight (halfSites J))) :=
    isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (mean_nonneg (weight_nonneg (halfSites J))))
  filter_upwards [eventually_lt_of_lt_liminf hlt hb] with N hn
  linarith only [hn, half_mean J N]

/-- Application with the projective and KING estimates supplied separately.
The coefficient saving is required only on the indicated set of scales. -/
theorem OZDI_LOGARITHMIC_DENSITY_of_heights {D : ℕ → ℕ} {H J : ℕ → ℝ} {ρ : ℝ}
    (hH : HeightBound D H) (hK : KingBound D H J) (hs : ρ ≤ logLower (halfSites J)) :
    ρ / 2 ≤ liminf (fun N : ℕ =>
      (∑ j ∈ OZDIAsym.NumericalDensity.sites N, (1 : ℝ) / j) / Real.log N) atTop := by
  rw [← OZDI_LOGARITHMIC_DENSITY_sites]
  exact OZDI_LOGARITHMIC_DENSITY_half (projection_of_heights hH hK) hs

#print axioms OZDI_LOGARITHMIC_DENSITY
#print axioms OZDI_LOGARITHMIC_DENSITY_half
#print axioms OZDI_LOGARITHMIC_DENSITY_of_heights

end Secondgen.Admission

end
