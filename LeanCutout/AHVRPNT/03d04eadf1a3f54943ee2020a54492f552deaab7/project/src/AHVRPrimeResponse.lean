import AHVRPrimeArithmetic
import AHVRPrimeIdentification
import AHVRPrimeSpectral

/-! The weighted logarithmic derivative and the analytic zero-counting limit. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

def exactResponse (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (characterResponse χ (responsePoint X t)).re

def weightedStatistic (r : ℝ → ℝ) (f : C_c(ℝ, ℝ)) : ℝ :=
  Real.pi⁻¹ * ∫ t, f t * r t

theorem exactResponse_continuous (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 2 ≤ X) :
    Continuous (exactResponse χ X) := by
  have hp : Continuous (responsePoint X) := by
    change Continuous (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
    simp only [Complex.mk_eq_add_mul_I]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hd := Character.completion_differentiable χ
  have hn (t : ℝ) : Character.completion χ (responsePoint X t) ≠ 0 := by
    apply Character.completion_ne_zero_right
    change (1 / 2 : ℝ) < 1 / 2 + width X
    linarith [width_pos hX]
  have hquot : Continuous (fun t : ℝ => deriv (Character.completion χ) (responsePoint X t) /
      Character.completion χ (responsePoint X t)) :=
    (hd.deriv.continuous.comp hp).div (hd.continuous.comp hp) hn
  exact Complex.continuous_re.comp hquot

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
