import OZDI_asym.LogarithmicDensity.Projection
import OZDI_asym.LogarithmicDensity.Hoffman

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
    by_cases hj : good j
    · have hw : weight good j = 1 := by simp [weight, hj]
      rw [hw]
      unfold good at hj
      rw [if_pos hj]
    · have hw : weight good j = 0 := by simp [weight, hj]
      rw [hw, zero_div]
      unfold good at hj
      rw [if_neg hj]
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

/-- For the half-saving conclusion, one needs estimates only at the
chosen scales. There is no cost or height restriction on the others. -/
theorem OZDI_LOGARITHMIC_DENSITY_on_scales {s : ℕ → Prop} {ρ : ℝ}
    (hs : ρ ≤ logLower s)
    (hp : ∀ᶠ n : ℕ in atTop, s n →
      1 - ((OZDIAsym.NumericalDensity.sites n).card : ℝ) / n ≤ 1 / 2 + projectionError n) :
    ρ / 2 ≤ logLower good := by
  let g (n : ℕ) := weight s n / 2
  have hprefix (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      g n ≤ (∑ i ∈ Finset.Icc 1 n, weight good i) / (n : ℝ) + ε := by
    filter_upwards [hp, projectionError_le ε hε] with n hn he
    rw [good_sum]
    dsimp only [g]
    unfold weight
    split
    · rename_i h
      linarith only [hn h, he]
    · rw [zero_div]
      exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hε.le
  apply lower_transfer (weight_nonneg good) (weight_le good) hprefix
  intro y hy
  have hlt : 2 * y < liminf (mean (weight s)) atTop :=
    lt_of_lt_of_le (by linarith only [hy] : 2 * y < ρ) hs
  have hb : IsBoundedUnder (· ≥ ·) atTop (mean (weight s)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (mean_nonneg (weight_nonneg s)))
  filter_upwards [eventually_lt_of_lt_liminf hlt hb] with N hn
  have he : 2 * mean g N = mean (weight s) N := by
    unfold mean
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    ring
  linarith only [he, hn]

/-- If J beats the half threshold, the prefix estimate is needed only
at that scale. No condition is imposed away from these scales. -/
theorem OZDI_LOGARITHMIC_DENSITY_half_local {J : ℕ → ℝ} {ρ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, halfSites J n →
      1 - ((OZDIAsym.NumericalDensity.sites n).card : ℝ) / n ≤
        J n / ((n : ℝ) * Real.log n) + projectionError n)
    (hs : ρ ≤ logLower (halfSites J)) : ρ / 2 ≤ logLower good := by
  apply OZDI_LOGARITHMIC_DENSITY_on_scales hs
  filter_upwards [h, eventually_ge_atTop (3 : ℕ)] with n hn h3
  intro hi
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp := mul_pos (zero_lt_one.trans hn1) (Real.log_pos hn1)
  have hj : J n / ((n : ℝ) * Real.log n) ≤ 1 / 2 := by
    apply (div_le_iff₀ hp).mpr
    linarith only [hi.2]
  exact (hn hi).trans (add_le_add hj le_rfl)

/-- Half the lower logarithmic density of the scales with J ≤ n log n / 2. -/
theorem OZDI_LOGARITHMIC_DENSITY_half {J : ℕ → ℝ} {ρ : ℝ}
    (h : ProjectionBound J) (hs : ρ ≤ logLower (halfSites J)) :
    ρ / 2 ≤ logLower (fun j => Transcendental ℚ (riemannZeta ((2 * j + 3 : ℕ) : ℂ))) := by
  refine OZDI_LOGARITHMIC_DENSITY_half_local ?_ hs
  unfold ProjectionBound at h
  filter_upwards [h] with n hn
  exact fun _ => hn

/-- Application with the projective and KING estimates supplied separately.
The coefficient saving is required only on the indicated set of scales. -/
theorem OZDI_LOGARITHMIC_DENSITY_of_heights {D : ℕ → ℕ} {H J : ℕ → ℝ} {ρ : ℝ}
    (hH : HeightBound D H) (hK : KingBound D H J) (hs : ρ ≤ logLower (halfSites J)) :
    ρ / 2 ≤ liminf (fun N : ℕ =>
      (∑ j ∈ OZDIAsym.NumericalDensity.sites N, (1 : ℝ) / j) / Real.log N) atTop := by
  rw [← OZDI_LOGARITHMIC_DENSITY_sites]
  exact OZDI_LOGARITHMIC_DENSITY_half (projection_of_heights hH hK) hs

/-- At the numerical interface, both height inequalities may be supplied
only on the scales where the relation saves at least one half. -/
theorem OZDI_LOGARITHMIC_DENSITY_local_heights {D : ℕ → ℕ} {H J : ℕ → ℝ} {ρ : ℝ}
    (hH : ∀ᶠ n : ℕ in atTop, halfSites J n →
      1 - ((OZDIAsym.NumericalDensity.sites n).card : ℝ) / n ≤
        (D n : ℝ) * (H n + Real.sqrt n) / ((n : ℝ) * Real.log n) + projectionError n)
    (hK : ∀ᶠ n : ℕ in atTop, halfSites J n → (D n : ℝ) * (H n + Real.sqrt n) ≤ J n)
    (hs : ρ ≤ logLower (halfSites J)) : ρ / 2 ≤ logLower good := by
  refine OZDI_LOGARITHMIC_DENSITY_half_local ?_ hs
  filter_upwards [hH, hK, eventually_ge_atTop (1 : ℕ)] with n h hn h1
  intro hi
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr h1 : (1 : ℝ) ≤ n)
  exact (h hi).trans (add_le_add
    (div_le_div_of_nonneg_right (hn hi) (mul_nonneg (Nat.cast_nonneg n) hl)) le_rfl)

#print axioms OZDI_LOGARITHMIC_DENSITY_sites
#print axioms OZDI_LOGARITHMIC_DENSITY
#print axioms OZDI_LOGARITHMIC_DENSITY_on_scales
#print axioms OZDI_LOGARITHMIC_DENSITY_half_local
#print axioms OZDI_LOGARITHMIC_DENSITY_half
#print axioms OZDI_LOGARITHMIC_DENSITY_of_heights
#print axioms OZDI_LOGARITHMIC_DENSITY_local_heights

/-- Application of the precise upstream statement with no KING estimates.
The pinned 4.33 package checks the deduction. The 4.34.1 entry point
supplies the theorem from the upstream library. -/
theorem OZDI_LOGARITHMIC_DENSITY_of_pi_oddZeta
    (h : OZDIAsym.HoffmanDensity.PiOddIndependent) :
    (1 : ℝ) / 2 ≤ logLower good := by
  rw [OZDI_LOGARITHMIC_DENSITY_sites]
  exact OZDIAsym.HoffmanDensity.half h

#print axioms OZDIAsym.HoffmanDensity.site
#print axioms OZDIAsym.HoffmanDensity.mass_eq_harmonic
#print axioms OZDIAsym.HoffmanDensity.half
#print axioms OZDI_LOGARITHMIC_DENSITY_of_pi_oddZeta

end Secondgen.Admission

end
