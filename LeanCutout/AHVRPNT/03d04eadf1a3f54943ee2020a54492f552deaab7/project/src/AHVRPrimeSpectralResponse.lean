import AHVRPrimeEuler
import AHVRPrimeArithmetic
import AHVRPrimeIdentification
import AHVRPrimeSpectral

/-! The weighted logarithmic derivative and the analytic zero-counting limit. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

def weightedStatistic (r : ℝ → ℝ) (f : C_c(ℝ, ℝ)) : ℝ :=
  Real.pi⁻¹ * ∫ t, f t * r t

/-- The pure spectral reconstruction already follows from the AHVR witness. -/
theorem zeroStatistic_from_logDerivative (χ : DirichletCharacter ℂ q)
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic (exactResponse χ X) f) atTop
      (𝓝 (zeroStatistic χ f)) := by
  have h := poisson_spectrum_weak_limit γ w.referenceSummable (f : ℝ → ℝ)
    f.continuous f.hasCompactSupport width_tendsto_zero width_eventually_pos
  rw [spectrumStatistic_eq_zeroStatistic w f] at h
  apply h.congr'
  filter_upwards [width_eventually_pos] with X hX
  unfold weightedStatistic
  apply congrArg (fun z : ℝ => Real.pi⁻¹ * z)
  apply integral_congr_ae
  filter_upwards with t
  exact congrArg (fun y : ℝ => f t * y)
    ((poissonIdentity_of_characterWitness w t (width X) hX).tsum_eq)

end AHVR.PrimeReconstruction
