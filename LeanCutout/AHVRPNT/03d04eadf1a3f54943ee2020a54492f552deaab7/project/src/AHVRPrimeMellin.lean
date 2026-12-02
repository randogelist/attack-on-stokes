import AHVRPrimeArithmetic
import AHVRPrimeFiniteMellin

/-! Identification of the full centered Mellin transform on the Euler half-plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace AHVR.PrimeReconstruction

/-- The full centered transform in an Euler half-plane where the boundary
term vanishes can be identified without analytic continuation. -/
theorem fullMellin_eq_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) (hi : IntegrableOn (mellinIntegrand χ s) (Ioi (1 : ℝ)))
    (hb : Tendsto (fun X : ℕ => (X : ℂ)^(-s) * psiError χ X) atTop (𝓝 0)) :
    fullMellin χ s = -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s - (if q = 1 then 1 / (s - 1) else 0) := by
  have hl : Tendsto (fun X : ℕ => ∫ t in (1 : ℝ)..(X : ℝ), mellinIntegrand χ s t)
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), mellinIntegrand χ s t)) :=
    intervalIntegral_tendsto_integral_Ioi _ hi tendsto_natCast_atTop_atTop
  have hsum := ((tendsto_const_nhds (x := principalIndicator q)).add hb).add (hl.const_mul s)
  have hlim : Tendsto (fun X : ℕ => principalIndicator q + (X : ℂ)^(-s) * psiError χ X +
      s * ∫ t in (1 : ℝ)..(X : ℝ), mellinIntegrand χ s t) atTop (𝓝 (fullMellin χ s)) := by
    simpa only [fullMellin, add_zero] using hsum
  refine tendsto_nhds_unique (hlim.congr' ?_) (correctedPrimeSum_tendsto_right χ hs)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  exact (correctedPrimeSum_eq_finiteMellin χ hX (zero_lt_one.trans hs)
    (hi.mono_set Ioc_subset_Ioi_self)).symm

end AHVR.PrimeReconstruction
