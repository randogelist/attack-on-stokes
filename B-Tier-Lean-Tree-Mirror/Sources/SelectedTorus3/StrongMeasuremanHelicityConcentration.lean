import StrongMeasuremanFixedLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Scalar estimates for positive transfer above viscous dissipation and for
testing its concentration with capped expectations on a single probability law. -/

open MeasureTheory
namespace StrongMeasureman.HelicityConcentration

/-- Power in excess of the reserved dissipation, pointwise in time. -/
def excess (power dissipation : ℝ) : ℝ := max (power - dissipation) 0

theorem excess_eq_zero {power dissipation : ℝ} :
    excess power dissipation = 0 ↔ power ≤ dissipation := by
  simp [excess]

theorem power_le_dissipation_add_excess (power dissipation : ℝ) :
    power ≤ dissipation + excess power dissipation := by
  unfold excess
  linarith [le_max_left (power - dissipation) 0]

theorem signed_excess_le_helical {T C D d ν Z : ℝ}
    (h : 2 * T ≤ 4 * C * D * Real.sqrt d) :
    excess (2 * T) (ν * Z) ≤ excess (4 * C * D * Real.sqrt d) (ν * Z) :=
  max_le_max (sub_le_sub_right h _) le_rfl

variable {ι : Type*} [MeasurableSpace ι]

/-- Apply with the measure on the physical QFB time window and
`M = G + total signed excess`, obtained by integrating the critical identity. -/
theorem budget_le_of_envelope (μ : Measure ι) (D Y Z : ι → ℝ) {ν M : ℝ}
    (hν : 0 < ν) (hM : 0 ≤ M) (hD : Integrable (fun t ↦ D t ^ 2) μ)
    (hZ : Integrable Z μ) (hZpos : ∀ᵐ t ∂μ, 0 ≤ Z t)
    (hinterp : ∀ᵐ t ∂μ, D t ^ 2 ≤ Y t * Z t) (hY : ∀ᵐ t ∂μ, Y t ≤ M)
    (hdiss : (∫ t, Z t ∂μ) ≤ M / ν) :
    (∫ t, D t ^ 2 ∂μ) / ν ^ 3 ≤ M ^ 2 / ν ^ 4 := by
  have h := integral_mono_ae hD (hZ.const_mul M) (by
    filter_upwards [hinterp, hY, hZpos] with t hi hy hz
    exact hi.trans (mul_le_mul_of_nonneg_right hy hz))
  rw [integral_const_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hdiss hM)
  calc
    _ ≤ (M * (M / ν)) / ν ^ 3 := div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by field_simp

open Set SingularClosure AttackOnStokes.XRegular MethbokeAddon.EhrenfestObstruction

/-- Apply the integrated envelope to the actual Fourier cutoff and its datum's
own QFB time. The physical interpolation and critical identity enter as premises. -/
theorem torusBudgetAction_le_of_envelope (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (n : ℕ) (Y Z : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hZ : IntegrableOn Z (Icc 0 (torusQFBWindow ν a)))
    (hZpos : ∀ t ∈ Icc 0 (torusQFBWindow ν a), 0 ≤ Z t)
    (hinterp : ∀ t ∈ Icc 0 (torusQFBWindow ν a), canonicalD ν hν a n t ^ 2 ≤ Y t * Z t)
    (hY : ∀ t ∈ Icc 0 (torusQFBWindow ν a), Y t ≤ M)
    (hdiss : (∫ t in Icc 0 (torusQFBWindow ν a), Z t) ≤ M / ν) :
    torusBudgetAction ν hν n a ≤ ENNReal.ofReal (M ^ 2 / ν ^ 4) := by
  let I := Icc 0 (torusQFBWindow ν a)
  have hc : ContinuousOn (fun t ↦ canonicalD ν hν a n t ^ 2) I :=
    ((canonicalD_continuousOn ν hν a n).pow 2).mono fun _ ht ↦ ht.1
  have hi : IntegrableOn (fun t ↦ canonicalD ν hν a n t ^ 2) I := hc.integrableOn_compact isCompact_Icc
  have h := budget_le_of_envelope (volume.restrict I) (canonicalD ν hν a n) Y Z
    hν hM hi hZ ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hZpos))
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hinterp))
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hY)) hdiss
  unfold torusBudgetAction action torusDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const (ν ^ 3))
    (ae_of_all _ fun t ↦ div_nonneg (sq_nonneg _) (by positivity)), integral_div]
  exact ENNReal.ofReal_le_ofReal h

/-- The two orthogonal helicities above the fixed radius have total critical
dissipation at most `Z`. The smaller one therefore satisfies `2 * d ≤ Z`. -/
theorem helical_excess_le_square {ν C D d Z : ℝ} (hν : 0 < ν)
    (hd : 0 ≤ d) (hminor : 2 * d ≤ Z) :
    excess (4 * C * D * Real.sqrt d) (ν * Z) ≤ 2 * (C * D) ^ 2 / ν := by
  apply max_le _ (by positivity)
  apply (le_div_iff₀ hν).mpr
  nlinarith [sq_nonneg (C * D - ν * Real.sqrt d), Real.sq_sqrt hd,
    mul_nonneg (sq_nonneg ν) (sub_nonneg.mpr hminor),
    show (ν * Real.sqrt d) ^ 2 = ν ^ 2 * d by rw [mul_pow, Real.sq_sqrt hd]]

/-- Integrated surplus on any moderate-enstrophy time set costs at most a
constant times the kinetic-energy dissipation there. Use the restricted time
measure on that set. No initial enstrophy bound enters this estimate. -/
theorem moderate_excess_le (μ : Measure ι) (D d Z : ι → ℝ) {ν C K : ℝ}
    (hν : 0 < ν) (hD : ∀ᵐ t ∂μ, 0 ≤ D t ∧ D t ≤ K)
    (hd : ∀ᵐ t ∂μ, 0 ≤ d t ∧ 2 * d t ≤ Z t)
    (hi : Integrable D μ)
    (he : Integrable (fun t ↦ excess (4 * C * D t * Real.sqrt (d t)) (ν * Z t)) μ) :
    (∫ t, excess (4 * C * D t * Real.sqrt (d t)) (ν * Z t) ∂μ) ≤
      (2 * C ^ 2 * K / ν) * ∫ t, D t ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae he (hi.const_mul _)
  filter_upwards [hD, hd] with t hD' hd'
  refine (helical_excess_le_square hν hd'.1 hd'.2).trans ?_
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD'.2 hD'.1)
    (show 0 ≤ 2 * C ^ 2 by positivity)
  calc
    2 * (C * D t) ^ 2 / ν ≤ (2 * C ^ 2 * (K * D t)) / ν :=
      div_le_div_of_nonneg_right (by nlinarith only [h]) hν.le
    _ = _ := by ring

variable (μ : Measure ι) [IsProbabilityMeasure μ]

private theorem integrable_cap {W : ι → ℝ} (hW : Measurable W) (hn : ∀ w, 0 ≤ W w)
    {x : ℝ} (hx : 0 ≤ x) : Integrable (fun w ↦ min (W w) x) μ := by
  refine (integrable_const x).mono' (hW.min measurable_const).aestronglyMeasurable ?_
  exact ae_of_all _ fun w ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn w) hx)]
    exact min_le_right _ _

/-- The capped expectation bounds the mass of all paths that cross the threshold. -/
theorem tail_mul_le_capped_mean {W : ι → ℝ} (hW : Measurable W) (hn : ∀ w, 0 ≤ W w)
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {w | x ≤ W w} * x ≤ ∫ w, min (W w) x ∂μ := by
  have hm : MeasurableSet {w | x ≤ W w} := measurableSet_le measurable_const hW
  rw [← smul_eq_mul, ← integral_indicator_const x hm]
  apply integral_mono ((integrable_const x).indicator hm) (integrable_cap μ hW hn hx)
  intro w
  by_cases hw : x ≤ W w
  · simp [hw]
  · simp [Set.indicator, hw, le_min (hn w) hx]

/-- Conversely a mass bound at level `b` controls the capped mean at all larger caps. -/
theorem capped_mean_le_tail {W : ι → ℝ} (hW : Measurable W) (hn : ∀ w, 0 ≤ W w)
    {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    (∫ w, min (W w) x ∂μ) ≤ b + μ.real {w | b < W w} * x := by
  have hm : MeasurableSet {w | b < W w} := measurableSet_lt measurable_const hW
  rw [← smul_eq_mul, ← integral_indicator_const x hm]
  have hi := (integrable_const (μ := μ) x).indicator hm
  have hb' : (∫ _ : ι, b ∂μ) = b := by simp
  nth_rw 1 [← hb']
  rw [← integral_add (integrable_const b) hi]
  apply integral_mono (integrable_cap μ hW hn hx) ((integrable_const b).add hi)
  intro w
  by_cases hw : b < W w
  · simpa [Set.indicator, hw] using (min_le_right (W w) x).trans (le_add_of_nonneg_left hb)
  · simpa [Set.indicator, hw] using (min_le_left (W w) x).trans (le_of_not_gt hw)

end StrongMeasureman.HelicityConcentration

namespace StrongMeasureman.TorusGaussian

open Filter MeasureTheory Measureman ModifiedNSE TorusModes ProbabilityTheory AttackOnStokes.XRegular
open MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

/-- A capped burst estimate on a high-probability band suffices for the registered
Gaussian. The domination premise uses the original datum's full QFB horizon.
The band, observable and cap may depend on the requested tolerance. -/
theorem regular_ae_of_capped_burst (ν : ℝ) (hν : 0 < ν)
    (hburst : ∀ ε : ℝ, 0 < ε → ∃ (band : Set Sample) (W : ℕ → Sample → ℝ)
        (x : ℝ) (M : ℕ), 0 < x ∧ standardLaw.real bandᶜ ≤ ε ∧
        (∀ n, Measurable (W n)) ∧ (∀ n ω, 0 ≤ W n ω) ∧
        (∀ n ω, ω ∈ band → W n ω < x → torusBudgetAction ν hν n (datum ω) ≤ M) ∧
        ∃ᶠ n in atTop, (∫ ω, min (W n ω) x ∂standardLaw) ≤ ε * x) :
    ∀ᵐ ω ∂standardLaw, Regular3 ν (datum ω).val := by
  apply (regular_ae_iff_frequently_small_prefix ν hν).mpr
  intro ε hε
  obtain ⟨band, W, x, M, hx, hband, hW, hn, hdom, hfreq⟩ :=
    hburst (ε / 3) (by positivity)
  refine ⟨M, hfreq.mono ?_⟩
  intro n hnth
  have ht := HelicityConcentration.tail_mul_le_capped_mean standardLaw (hW n) (hn n) hx.le
  have hmass := (mul_le_mul_iff_left₀ hx).mp (ht.trans hnth)
  have hsub : {ω | (M : ℝ≥0∞) < prefixBudgetAction ν hν n (datum ω)} ⊆
      bandᶜ ∪ {ω | x ≤ W n ω} := by
    intro ω hω
    by_cases hmem : ω ∈ band
    · right
      exact le_of_not_gt fun hl ↦ (not_le_of_gt hω)
        ((prefixBudgetAction_le ν hν (datum ω) n).trans (hdom n ω hmem hl))
    · exact Or.inl hmem
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

end StrongMeasureman.TorusGaussian
