import AHVRWitnessData
import AHVRPrimeZeroResidue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Bounded

/-! The v6 witness gives the Poisson law by uniqueness of the derivative of its
positive amplitude. Taking a horizontal residue recovers the number of
occurrences over each height; hence the witness counts the analytic zeros of
the specified completion, with their true multiplicities. -/

noncomputable section

open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}

/-- Recover the arithmetic Poisson identity from the two normalized amplitude derivatives. -/
theorem poissonIdentity_of_characterWitness (w : CharacterWitness χ ι γ) :
    PoissonIdentity χ γ := by
  classical
  intro t a ha
  have hpos : 0 < Character.amplitude χ t a := by
    rw [w.determinant t a ha]
    exact diagonalProduct_pos w.referenceSummable t ha
  have he := (Character.amplitude_hasDerivAt_of_ne_zero χ t hpos.ne').unique (w.ode t a ha)
  rw [(diagonalResolvent_columns_hasSum w.referenceSummable t ha).tsum_eq] at he
  have hc := mul_right_cancel₀ hpos.ne' he
  have hv : (characterResponse χ (chart a t)).re = a * resolventTrace γ t a := by
    change 2 * (characterResponse χ (chart a t)).re = 2 * a * resolventTrace γ t a at hc
    linarith only [hc]
  rw [hv]
  unfold resolventTrace
  apply ((resolventWeight_summable w.referenceSummable t ha).hasSum.mul_left a).congr_fun
  intro i
  simp [resolventWeight, sub_sq_comm (γ i) t, div_eq_mul_inv]

/-- Shrinking the Poisson width isolates the entire fiber over a specified ordinate. -/
theorem poisson_fiber_tendsto (h : PoissonIdentity χ γ) (t : ℝ) :
    Tendsto (fun a : ℝ => a * (characterResponse χ (chart a t)).re) (𝓝[>] 0)
      (𝓝 (∑' i, if γ i = t then (1 : ℝ) else 0)) := by
  classical
  let K (a : ℝ) (i : ι) := a^2 / ((t - γ i)^2 + a^2)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hlim (i : ι) : Tendsto (fun a => K a i) (𝓝[>] 0)
      (𝓝 (if γ i = t then (1 : ℝ) else 0)) := by
    by_cases hi : γ i = t
    · rw [if_pos hi]
      apply tendsto_const_nhds.congr'
      filter_upwards [hpos] with a ha
      simp [K, hi, ha.ne']
    · rw [if_neg hi]
      have hne : t - γ i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
      have hden : (t - γ i)^2 + (0 : ℝ)^2 ≠ 0 := by simp [hne]
      have hc : ContinuousAt (fun a : ℝ => K a i) 0 :=
        (by fun_prop : ContinuousAt (fun a : ℝ => a^2) 0).div (by fun_prop) hden
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa [K] using hc.tendsto)
  have hbound : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ‖K a i‖ ≤ resolventWeight (γ i) t 1 := by
    filter_upwards [hpos, hsmall] with a ha ha1 i
    have hd : 0 < (t - γ i)^2 + a^2 := by positivity
    have he : 0 < (t - γ i)^2 + 1 := by positivity
    have ha2 : a^2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1.le)]
    have hprod := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (t - γ i))
    rw [show ‖K a i‖ = K a i by apply Real.norm_of_nonneg; dsimp [K]; positivity]
    simp only [K, resolventWeight, one_pow, sub_sq_comm (γ i) t]
    rw [div_le_div_iff₀ hd he]
    nlinarith only [hprod]
  have hb := tendsto_tsum_of_dominated_convergence
      (resolventWeight_summable (spectrum_summable_of_poisson h) t zero_lt_one) hlim hbound
  apply hb.congr'
  filter_upwards [hpos] with a ha
  rw [← (h t a ha).tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro i
  dsimp [K]
  ring

theorem multiplicity_eq_spectral_fiber (w : CharacterWitness χ ι γ) (t : ℝ) :
    (multiplicity χ t : ℝ) = ∑' i, if γ i = t then (1 : ℝ) else 0 :=
  tendsto_nhds_unique (characterResponse_scaled_tendsto χ t)
    (poisson_fiber_tendsto (poissonIdentity_of_characterWitness w) t)

private theorem testSpectrumSummable (w : CharacterWitness χ ι γ) (f : C_c(ℝ, ℝ)) :
    Summable (fun i => f (γ i)) := by
  let g (t : ℝ) := ‖f t‖ * (1 + t^2)
  have hg : Continuous g := f.continuous.norm.mul (by fun_prop)
  have hc : HasCompactSupport g := f.hasCompactSupport.norm.mul_right
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  apply (w.referenceSummable.mul_left M).of_norm_bounded
  intro i
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity : 0 < 1 + (γ i)^2)]
  exact (le_abs_self (g (γ i))).trans (hM _)

/-- The sum of a weight over one spectral fiber is its value times the analytic multiplicity. -/
theorem tsum_spectral_fiber (w : CharacterWitness χ ι γ) (f : ℝ → ℝ) (t : ℝ) :
    (∑' i : γ ⁻¹' {t}, f (γ i)) = (multiplicity χ t : ℝ) * f t := by
  classical
  rw [multiplicity_eq_spectral_fiber w t, ← tsum_mul_right]
  refine (tsum_subtype (γ ⁻¹' {t}) (fun i => f (γ i))).trans ?_
  apply tsum_congr
  intro i
  by_cases hi : γ i = t <;> simp [Set.indicator, hi]

/-- Pushforward of the witness counting measure agrees on every compactly
supported continuous test with the intrinsic analytic multiplicity statistic. -/
theorem spectrumStatistic_eq_zeroStatistic (w : CharacterWitness χ ι γ) (f : C_c(ℝ, ℝ)) :
    (∑' i, f (γ i)) = zeroStatistic χ f := by
  classical
  rw [zeroStatistic, ← ((testSpectrumSummable w f).hasSum.tsum_fiberwise γ).tsum_eq]
  exact tsum_congr (tsum_spectral_fiber w f)

end AHVR.PrimeReconstruction
