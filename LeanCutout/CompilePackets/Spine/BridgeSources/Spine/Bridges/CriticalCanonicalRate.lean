import Spine.Bridges.CriticalVelocityFamilies
import PriorityIdentities.FouriermanWeightedRate

namespace AttackOnStokes.Bridges.CriticalCanonicalRate

open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalLifetime CriticalEndpoint
open CriticalVelocityContinuity CriticalVelocityIntegrability Mejor.Fourierman
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 850000

variable {d : ℕ} {G : Type*} [MeasurableSpace G]

/-- A common physical velocity curve in unweighted L¹, together with the
uniform moment bounds in the physical wave convention used by the rate. -/
def State (μ : Measure G) (wave : G → Velocity d) (a b : ℝ) (f : ℝ → G → Velocity d) : Prop :=
  ∃ F : Icc a b → Lp (Velocity d) 1 μ, Continuous F ∧ (∀ t, ⇑(F t) =ᵐ[μ] f t) ∧
    FouriermanUniformMoments μ wave (fun t ξ => F t ξ)

theorem of_families (μ : Measure G) (freq : G → EuclideanSpace ℝ (Fin d)) (wave : G → Velocity d)
    (hw : Measurable wave) (hn : ∀ ξ, ‖wave ξ‖ = 2*Real.pi*‖freq ξ‖)
    {a b : ℝ} (f : ℝ → G → Velocity d)
    (hf : ∀ j : ℕ, UniformL1 μ a b (fun t ξ => (1+‖freq ξ‖)^j • f t ξ)) :
    State μ wave a b f := by
  obtain ⟨F,_,cF,hF⟩ := hf 0
  have rep (t : Icc a b) : ⇑(F t) =ᵐ[μ] f t := by simpa using (hF t).2
  refine ⟨F,cF,rep,?_⟩
  intro n
  obtain ⟨w,C,_,ww⟩ := hf n
  have pos : 0 ≤ (2*Real.pi)^n := by positivity
  refine ⟨(2*Real.pi)^n * max C 0, mul_nonneg pos (le_max_right _ _), ?_⟩
  intro t
  have dom := (L1.integrable_coeFn (w t)).norm.const_mul ((2*Real.pi)^n)
  have bound : ∀ᵐ ξ ∂μ, ‖wave ξ‖^n * ‖F t ξ‖ ≤ (2*Real.pi)^n * ‖w t ξ‖ := by
    filter_upwards [rep t,(ww t).2] with ξ he hv
    rw [he,hv,hn,mul_pow,norm_smul,Real.norm_of_nonneg (by positivity)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖freq ξ‖ ≤ 1+‖freq ξ‖) n) (norm_nonneg _)) pos
  have hi : Integrable (fun ξ => ‖wave ξ‖^n * ‖F t ξ‖) μ := by
    apply dom.mono' ((hw.norm.pow_const n).aestronglyMeasurable.mul (L1.integrable_coeFn (F t)).norm.aestronglyMeasurable)
    filter_upwards [bound] with ξ hh
    exact (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ).le.trans hh
  refine ⟨hi, (integral_mono_ae hi dom bound).trans ?_⟩
  rw [integral_const_mul, ← L1.norm_eq_integral_norm]
  exact mul_le_mul_of_nonneg_left ((ww t).1.trans (le_max_left _ _)) pos

theorem wave_norm (ξ : EuclideanSpace ℝ (Fin d)) : ‖fouriermanWave ξ.ofLp‖ = 2*Real.pi*‖ξ‖ := by
  rw [fourierman_wave_norm,← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg ξ)]

/-- The state for the whole-space Fourierman momentum rate at every time
on any compact positive slab of the canonical small-data solution. -/
theorem euclidean (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalEuclidean.M n))
    (small : CriticalDomainBudget.euclideanD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) :
    State volume (fun ξ : FourierTrace.Euclidean (n+2) => fouriermanWave ξ.ofLp) δ T
      (fun t => coefficients _ ((n:ℝ)/2) (velocity _ true (SpatialFlux.Euclidean.B n) hν a t)) :=
  of_families volume id _ (by unfold fouriermanWave; fun_prop) wave_norm _
    (CriticalVelocityFamilies.euclidean n hν a small hd hle)

/-- The same normalization for the physical velocity on the full integer
lattice, with its zero-mean mode preserved. -/
theorem periodic (n : ℕ) {ν : ℝ} (hν : 0 < ν) (a : H (CriticalPeriodic.M n false))
    (small : CriticalDomainBudget.periodicD n * ‖Q (physical _ true) n a‖ < ν)
    {δ T : ℝ} (hd : 0 < δ) (hle : δ ≤ T) :
    State Measure.count (fun k : Fin (n+2) → ℤ => fouriermanWave (latticeFrequency k).ofLp) δ T
      (fun t => CriticalSpatialSynthesis.periodicCoefficients n (velocity _ true (SpatialFlux.Periodic.B n false) hν a t)) :=
  of_families _ latticeFrequency _ (measurable_of_countable _) (fun k => wave_norm (latticeFrequency k)) _
    (CriticalVelocityFamilies.periodic n hν a small hd hle)

/-- The measured physical wave is subadditive under frequency convolution. -/
theorem wave_sub {G : Type*} [Sub G] (freq : G → EuclideanSpace ℝ (Fin d))
    (hf : ∀ x y, freq (x-y) = freq x - freq y) (x y : G) :
    ‖fouriermanWave (freq x).ofLp‖ ≤ ‖fouriermanWave (freq y).ofLp‖ +
      ‖fouriermanWave (freq (x-y)).ofLp‖ := by
  simp only [wave_norm,hf]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := norm_add_le (freq y) (freq x - freq y)
  simpa only [add_sub_cancel] using he

/-- All weighted rates for one and the same continuous physical velocity.
The Fourierman rate includes viscosity, convection and the reconstructed pressure. -/
theorem momentum [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant]
    (freq : G → EuclideanSpace ℝ (Fin d))
    (hw : Measurable (fun z => fouriermanWave (freq z).ofLp))
    (hf : ∀ x y, freq (x-y) = freq x - freq y) (ν : ℝ)
    {a b : ℝ} (f : ℝ → G → Velocity d)
    (state : State μ (fun z => fouriermanWave (freq z).ofLp) a b f) :
    ∃ F : Icc a b → Lp (Velocity d) 1 μ, Continuous F ∧ (∀ t, ⇑(F t) =ᵐ[μ] f t) ∧
      ∀ n : ℕ, ∃ (R : Icc a b → Lp (Velocity d) 1 μ) (C : ℝ), Continuous R ∧ ∀ t,
        ‖R t‖ ≤ C ∧ ⇑(R t) =ᵐ[μ] fun ξ => ‖fouriermanWave (freq ξ).ofLp‖^n •
          fouriermanMomentumRate μ (fun z => fouriermanWave (freq z).ofLp) ν (F t) ξ := by
  obtain ⟨F,cF,rep,hm⟩ := state
  exact ⟨F,cF,rep, fourierman_weighted_momentum_rate μ _ hw (wave_sub freq hf) ν F cF hm⟩

#print axioms momentum

#print axioms of_families
#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.CriticalCanonicalRate
