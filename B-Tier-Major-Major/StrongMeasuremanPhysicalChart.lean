import Spine.Bridges.PeriodicFlux
import MethbokeAddon.WeakFouriermanB.PhysicalFourier
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The order-one homogeneous periodic chart of a physical smooth, solenoidal,
mean-zero field on the unit three-torus. The normalization is the physical
gradient integral, and the decoded coefficients are the original cube integrals. -/

namespace StrongMeasureman.PhysicalChart

open AttackOnStokes.Bridges MeasureTheory Set SingularClosure MethbokeAddon.WeakFouriermanB
open scoped ENNReal InnerProductSpace ComplexConjugate BigOperators
noncomputable section

abbrev M := FourierTrace.periodic 3 true

private def vector (v : Field) (k : Frequency) : FourierTrace.Velocity 3 :=
  WithLp.toLp 2 (datumFourierCoeff v k)

private def amp (v : Field) (k : FourierTrace.Lattice 3) : FourierTrace.Velocity 3 :=
  M.m k ^ ((1 : ℝ) / 2) • vector v k.val

private def modeEnergy (v : Field) (k : Frequency) : ℝ :=
  (4 * Real.pi ^ 2) * ∑ i : Fin 3, (galerkinFreqSq k : ℝ) * Complex.normSq (datumFourierCoeff v k i)

private theorem norm_amp_sq (v : Field) (k : FourierTrace.Lattice 3) :
    ‖amp v k‖ ^ 2 = modeEnergy v k := by
  have hm : 0 ≤ M.m k := zero_le_one.trans (M.one_le k)
  have he : M.m k = (4 * Real.pi ^ 2) * (galerkinFreqSq k.val : ℝ) := by
    change 0 + FourierTrace.latticeEigen k = _
    simp only [zero_add, FourierTrace.latticeEigen, galerkinFreqSq, Int.cast_sum, Int.cast_pow]
  rw [amp, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hm _), mul_pow,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt hm, he, EuclideanSpace.norm_sq_eq]
  simp only [modeEnergy, ← Finset.mul_sum, vector, PiLp.toLp_apply, Complex.sq_norm]
  ring

private theorem amp_hasSum (v : Field) (hv : SmoothSigmaZero v) :
    HasSum (fun k : FourierTrace.Lattice 3 => ‖amp v k‖ ^ 2) (physicalDissipation v) := by
  have hs := smoothSigmaZero_fourierEnstrophy_summable v hv
  have hsum : HasSum (modeEnergy v) (physicalDissipation v) := by
    rw [smoothSigmaZero_dissipation_eq_fourierEnstrophy v hv, fourierEnstrophy_eq_modes_components _ hs]
    have hmode : Summable (fun k : Frequency =>
        ∑ i : Fin 3, (galerkinFreqSq k : ℝ) * Complex.normSq (datumFourierCoeff v k i)) := by
      simpa only [FourierEnstrophyTerm, tsum_fintype] using hs.prod
    exact hmode.hasSum.mul_left _
  have hsupp : Function.support (modeEnergy v) ⊆ {k : Frequency | k ≠ 0} := by
    intro k hk he
    subst k
    exact hk (by simp [modeEnergy, galerkinFreqSq])
  have hh := (hasSum_subtype_iff_of_support_subset hsupp).2 hsum
  change HasSum (fun k : FourierTrace.Lattice 3 => modeEnergy v k.val) (physicalDissipation v) at hh
  simpa only [norm_amp_sq] using hh

private theorem mem_amp (v : Field) (hv : SmoothSigmaZero v) : MemLp (amp v) 2 M.μ := by
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable (amp v)).aestronglyMeasurable).2
  apply integrable_count_iff.2
  simpa only [norm_pow, norm_norm] using (amp_hasSum v hv).summable

private theorem exists_chart (v : Field) (hv : SmoothSigmaZero v) :
    ∃ q : FluxChart.H M, FourierTrace.coefficients M 1 q =ᵐ[M.μ] fun k => vector v k.val := by
  apply FourierTrace.of_coefficients M 1 _ (mem_amp v hv)
  apply Measure.ae_count_iff.mpr
  intro k
  constructor
  · intro i
    exact datumFourierCoeff_reality v k.val i
  · simpa only [FourierTrace.periodic, M, vector, PiLp.toLp_apply, Complex.ofReal_intCast]
      using smoothSigmaZero_fourier_solenoidal hv k.val

/-- Order-one homogeneous chart of a physical datum. -/
def chart (v : Field) (hv : SmoothSigmaZero v) : FluxChart.H M := (exists_chart v hv).choose

private theorem decoded (v : Field) (hv : SmoothSigmaZero v) (k : FourierTrace.Lattice 3) :
    FourierTrace.coefficients M 1 (chart v hv) k = vector v k.val :=
  Measure.ae_count_iff.mp (exists_chart v hv).choose_spec k

/-- The periodic flux chart reads the literal Fourier coefficients, including the zero mode. -/
theorem raw_chart (v : Field) (hv : SmoothSigmaZero v) (k : Frequency) (i : Fin 3) :
    SpatialFlux.Periodic.raw 1 true (chart v hv) k i = datumFourierCoeff v k i := by
  by_cases hk : k = 0
  · subst k
    rw [SpatialFlux.Periodic.raw_zero, smoothSigmaZero_fourier_meanZero hv i]
    rfl
  · change SpatialFlux.Periodic.raw 1 true (chart v hv) (⟨k,hk⟩ : FourierTrace.Lattice 3).val i = _
    rw [SpatialFlux.Periodic.raw_sub]
    change FourierTrace.coefficients M (SpatialFlux.alpha 1) (chart v hv) ⟨k,hk⟩ i = _
    rw [show SpatialFlux.alpha 1 = 1 by norm_num [SpatialFlux.alpha], decoded]
    rfl

/-- Raw L² coordinates of the chart element are the weighted physical coefficients. -/
theorem weighted_chart_apply (v : Field) (hv : SmoothSigmaZero v) (k : FourierTrace.Lattice 3) :
    (chart v hv).val k = M.m k ^ ((1 : ℝ) / 2) • WithLp.toLp 2 (datumFourierCoeff v k.val) := by
  rw [← FluxNorm.weighted_raw M 1 (chart v hv) k, FluxNorm.weighted, decoded]
  rfl

/-- The squared chart norm equals the native physical enstrophy exactly. -/
theorem norm_chart_sq (v : Field) (hv : SmoothSigmaZero v) :
    ‖chart v hv‖ ^ 2 = physicalDissipation v := by
  let q := chart v hv
  have heq (k : FourierTrace.Lattice 3) : q.val k = amp v k := weighted_chart_apply v hv k
  change ‖q.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq, heq]
  have hi := (memLp_two_iff_integrable_sq_norm (mem_amp v hv).1).1 (mem_amp v hv)
  change Integrable (fun k => ‖amp v k‖ ^ 2) Measure.count at hi
  rw [show M.μ = Measure.count by rfl, integral_countable hi]
  simpa [Measure.real, measureReal_def] using (amp_hasSum v hv).tsum_eq

#print axioms raw_chart
#print axioms norm_chart_sq
end
end StrongMeasureman.PhysicalChart
