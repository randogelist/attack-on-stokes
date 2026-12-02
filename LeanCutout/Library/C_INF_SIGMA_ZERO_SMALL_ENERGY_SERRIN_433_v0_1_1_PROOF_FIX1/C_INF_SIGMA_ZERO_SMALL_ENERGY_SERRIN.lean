import C_INF_SIGMA_ZERO_SMALL_CLASS
import C_INF_SMALL_TIME_ENERGY

/-!
# C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN

STATUS = A_TIER_CANDIDATE.
EXTERNAL_COMPILER = native Windows Lean 4.33.0, cached Mathlib.
LOCAL_LEAN_EXECUTIONS = 0.

The initial datum belongs to the concrete, previously audited class.
All norm profiles below are actual Fourier or Lp quantities of one field path.
The differentiated energy law and Sobolev interpolation remain explicit
premises. Invariant smallness, integral budgets, and Serrin integrability
are conclusions. No existence or continuation of an NSE evolution is asserted.
-/

set_option autoImplicit false
set_option Elab.async true

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

noncomputable section
namespace CInfSigmaZeroSmallEnergy

open CInfSigmaZeroSmall

abbrev Path := ℝ → Field

/-- The actual homogeneous H^(3/2) Fourier density. -/
def dissipationDensity (f : Field) (k : Frequency) : ℝ :=
  frequency k ^ 3 * ∑ i : Fin 3, ‖fourierCoeff f k i‖ ^ 2

def dissipationMass (f : Field) : ℝ≥0∞ :=
  ∑' k : Frequency, ENNReal.ofReal (dissipationDensity f k)

def dissipationSize (f : Field) : ℝ≥0∞ :=
  dissipationMass f ^ (1 / 2 : ℝ)

def dissipationNorm (f : Field) : ℝ := (dissipationSize f).toReal

def FiniteDissipationNorm (f : Field) : Prop := dissipationSize f ≠ ⊤

/-- The actual normalized spatial L^6 norm; slice finiteness is required below. -/
def l6Norm (f : Field) : ℝ := (eLpNorm f 6 torusMeasure).toReal

def serrinDensity (f : Field) : ℝ := l6Norm f ^ 4

def SpacetimeMeasurable (u : Path) (T : ℝ) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Torus => u z.1 z.2)
    ((volume.restrict (Icc 0 T)).prod torusMeasure)

/-- Concrete finite-interval (4,6) Serrin criterion for the same field path. -/
def Serrin46On (u : Path) (T : ℝ) : Prop :=
  SpacetimeMeasurable u T ∧
  (∀ t ∈ Icc 0 T, MemLp (u t) 6 torusMeasure) ∧
  IntervalIntegrable (fun t => serrinDensity (u t)) volume 0 T

/-- Local analytic premises. No invariant radius or integrated estimate is a field. -/
structure CriticalSlabData (ν C3 C6 T : ℝ) (u : Path) where
  production : ℝ → ℝ
  criticalFinite : ∀ t ∈ Icc 0 T, FiniteCriticalNorm (u t)
  dissipationFinite : ∀ t ∈ Icc 0 T, FiniteDissipationNorm (u t)
  criticalContinuous : ContinuousOn (fun t => criticalNorm (u t)) (Icc 0 T)
  dissipationContinuous : ContinuousOn (fun t => dissipationNorm (u t)) (Icc 0 T)
  productionContinuous : ContinuousOn production (Icc 0 T)
  criticalDerivative : ∀ t ∈ Ioo 0 T,
    HasDerivAt (fun s => criticalNorm (u s) ^ 2) (2 * production t) t
  criticalEnergy : ∀ t ∈ Icc 0 T,
    production t + ν * dissipationNorm (u t) ^ 2 ≤
      C3 ^ 3 * criticalNorm (u t) * dissipationNorm (u t) ^ 2
  spacetimeMeasurable : SpacetimeMeasurable u T
  l6Mem : ∀ t ∈ Icc 0 T, MemLp (u t) 6 torusMeasure
  densityMeasurable : AEStronglyMeasurable (fun t => serrinDensity (u t))
    (volume.restrict (Icc 0 T))
  interpolation : ∀ t ∈ Icc 0 T,
    serrinDensity (u t) ≤
      C6 ^ 4 * criticalNorm (u t) ^ 2 * dissipationNorm (u t) ^ 2

theorem dissipationNorm_nonneg (f : Field) : 0 ≤ dissipationNorm f :=
  ENNReal.toReal_nonneg

theorem serrinDensity_nonneg (f : Field) : 0 ≤ serrinDensity f := by
  unfold serrinDensity
  positivity

/-- Temporal integrability follows by domination; it is not a slab-data field. -/
theorem serrin_density_integrable
    {ν C3 C6 T : ℝ} {u : Path} (hT : 0 ≤ T)
    (H : CriticalSlabData ν C3 C6 T u) :
    IntervalIntegrable (fun t => serrinDensity (u t)) volume 0 T := by
  have hG : ContinuousOn
      (fun t => C6 ^ 4 * criticalNorm (u t) ^ 2 * dissipationNorm (u t) ^ 2)
      (Icc 0 T) :=
    (continuousOn_const.mul (H.criticalContinuous.pow 2)).mul
      (H.dissipationContinuous.pow 2)
  have hGi : IntegrableOn
      (fun t => C6 ^ 4 * criticalNorm (u t) ^ 2 * dissipationNorm (u t) ^ 2)
      (Icc 0 T) := hG.integrableOn_Icc
  have hPi : IntegrableOn (fun t => serrinDensity (u t)) (Icc 0 T) := by
    apply Integrable.mono' hGi H.densityMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (serrinDensity_nonneg (u t))]
    exact H.interpolation t ht
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 hPi

theorem serrin46_of_slab_data
    {ν C3 C6 T : ℝ} {u : Path} (hT : 0 ≤ T)
    (H : CriticalSlabData ν C3 C6 T u) : Serrin46On u T :=
  ⟨H.spacetimeMeasurable, H.l6Mem, serrin_density_integrable hT H⟩

/-- The coercivity gap is fixed by the admitted initial datum. -/
def initialGap (ν C3 : ℝ) (u0 : Field) : ℝ :=
  ν - C3 ^ 3 * criticalNorm u0

/-- All quantities belong to the same path and the same finite time slab. -/
def EnergySerrinBudget (ν C3 C6 T : ℝ) (u0 : Field) (u : Path) : Prop :=
  7 * ν / 8 < initialGap ν C3 u0 ∧
  (∀ t ∈ Icc 0 T,
    criticalNorm (u t) ≤ criticalNorm u0 ∧
    criticalNorm (u t) ^ 2 + 2 * initialGap ν C3 u0 *
      (∫ s in (0 : ℝ)..t, dissipationNorm (u s) ^ 2) ≤ criticalNorm u0 ^ 2 ∧
    criticalNorm (u t) ^ 4 + 4 * initialGap ν C3 u0 *
      (∫ s in (0 : ℝ)..t,
        criticalNorm (u s) ^ 2 * dissipationNorm (u s) ^ 2) ≤ criticalNorm u0 ^ 4) ∧
  Serrin46On u T ∧
  (∫ t in (0 : ℝ)..T, serrinDensity (u t)) ≤
    C6 ^ 4 * criticalNorm u0 ^ 4 / (4 * initialGap ν C3 u0)

/-- The admitted datum supplies strict positive coercivity. -/
theorem initialGap_pos {ν C3 : ℝ} (hC3 : 0 < C3)
    {u0 : Field} (hu0 : u0 ∈ K ν C3) : 0 < initialGap ν C3 u0 := by
  have hν := viscosity_pos_of_mem_K hC3 hu0
  have hgap := coercivity_of_mem_K hC3 hu0
  change 0 < ν - C3 ^ 3 * criticalNorm u0
  linarith

/-- The actual admitted class feeds the independent first-exit and FTC edges.
Every analytic path premise is retained in `CriticalSlabData`. -/
theorem C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN
    (ν C3 C6 T : ℝ) (hC3 : 0 < C3) (hT : 0 ≤ T)
    (u0 : Field) (hu0 : u0 ∈ K ν C3)
    (u : Path) (hinit : u 0 = u0)
    (H : CriticalSlabData ν C3 C6 T u) :
    EnergySerrinBudget ν C3 C6 T u0 u := by
  have hν : 0 < ν := viscosity_pos_of_mem_K hC3 hu0
  have hc : 0 < C3 ^ 3 := by positivity
  have hnorm0 : criticalNorm (u 0) = criticalNorm u0 := congrArg criticalNorm hinit
  have hinitial : criticalNorm (u 0) < ν / (8 * C3 ^ 3) := by
    rw [hnorm0]
    exact criticalNorm_lt_of_mem_K hu0
  have henergy := CInfSmallTimeEnergy.critical_energy_quartic
    hν hc H.criticalContinuous H.dissipationContinuous H.productionContinuous
    (fun t _ => criticalNorm_nonneg (u t))
    H.criticalDerivative H.criticalEnergy hinitial
  have hμ : 0 < CInfSmallTimeEnergy.gap ν (C3 ^ 3) (criticalNorm (u 0)) := by
    simpa only [CInfSmallTimeEnergy.gap, hnorm0, initialGap] using
      initialGap_pos hC3 hu0
  have hP := CInfSmallTimeEnergy.serrin_budget_from_quartic
    hμ hT H.criticalContinuous H.dissipationContinuous
    (serrin_density_integrable hT H) H.interpolation
    (henergy.2 T ⟨hT, le_rfl⟩).2.2
  refine ⟨?_, ?_, serrin46_of_slab_data hT H, ?_⟩
  · simpa only [CInfSmallTimeEnergy.gap, hnorm0, initialGap] using henergy.1
  · intro t ht
    simpa only [CInfSmallTimeEnergy.gap, hnorm0, initialGap] using henergy.2 t ht
  · simpa only [CInfSmallTimeEnergy.gap, hnorm0, initialGap] using hP

end CInfSigmaZeroSmallEnergy
end

#print axioms CInfSigmaZeroSmallEnergy.dissipationNorm_nonneg
#print axioms CInfSigmaZeroSmallEnergy.serrinDensity_nonneg
#print axioms CInfSigmaZeroSmallEnergy.serrin_density_integrable
#print axioms CInfSigmaZeroSmallEnergy.serrin46_of_slab_data
#print axioms CInfSigmaZeroSmallEnergy.initialGap_pos
#print axioms CInfSigmaZeroSmallEnergy.C_INF_SIGMA_ZERO_SMALL_ENERGY_SERRIN
