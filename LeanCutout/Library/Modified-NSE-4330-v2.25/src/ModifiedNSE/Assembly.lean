import ModifiedNSE.Canonical
import ModifiedNSE.Boxes
import MethbokeAddon.WeakFouriermanB.LocalExistence

/-! The dimensionless physical peak on positive horizons, including endpoint
blow-up detection and the sampled whole-space versus periodic coverage test. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open SingularClosure MethbokeAddon MethbokeAddon.WeakFouriermanB
open scoped ENNReal

/-- The normalization on positive time windows is √H / (ν √ν). -/
def normalizedPeak {d : ℕ} (modes : ℕ → Finset (Mode d)) (c : Family d)
    (ν H : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt H / (ν * Real.sqrt ν)) *
    Filter.atTop.liminf (windowPeak modes c H)

/-- The native local estimate already gives a finite cutoff peak on a common
window for every datum of enstrophy at most R, independently of approximation. -/
theorem normalizedPeak_finite_on_local_window (ν R : ℝ) (hν : 0 < ν)
    (hR : 0 ≤ R) (a : Field) (ha : SmoothSigmaZero a) (hinit : physicalDissipation a ≤ R) :
    normalizedPeak cutoffModes (canonicalCoefficients ν hν a ha) ν
      (localGalerkinTime ν R) < ⊤ := by
  have hb : PeakBound cutoffModes (canonicalCoefficients ν hν a ha) (localGalerkinTime ν R) := by
    refine ⟨2 * (R + 1), ?_⟩
    intro N t ht htH
    rw [spectralSquare_three_eq_dissipation]
    exact (galerkin_uniform_local_enstrophy_accumulation ν R hν hR a ha hinit N
      (canonicalGalerkinSolution ν hν a ha N) t ⟨ht, htH⟩).1
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((cofinalPeakBound_iff_liminf_lt_top _).mp (cofinalPeakBound_of_peakBound hb))

/-- A data-only sufficient global regularity criterion. The native physical
local solution reaches strictly past the QFB cutoff. -/
theorem regular3_of_cutoff_lt_localWindow (ν R : ℝ) (hν : 0 < ν)
    (hR : 0 ≤ R) (a : Field) (ha : SmoothSigmaZero a) (hinit : physicalDissipation a ≤ R)
    (hfit : QuasiFeffermanB.cutoff (criticalL2Representative a) ν < localGalerkinTime ν R) :
    Native.Regular3 ν a := by
  obtain ⟨v, q, localFront⟩ := local_initial_classical_front_exists ν R hν hR a ha hinit
  obtain ⟨τ, u, p, front⟩ := smooth_datum_maximal_classical_front_exists ν hν a ha
  have hcut := QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a) hν
  have hbefore := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hcut).mpr hfit).trans_le
    (front.no_extension _ v q (localGalerkinTime_pos hν hR) localFront)
  obtain ⟨_, U, P, hg, _⟩ :=
    maximal_classical_front_global_of_strict_cutoff ν a u p τ hν front hbefore
  exact ⟨U, P, hg⟩

/-- Choosing R equal to the datum's squared gradient norm leaves one explicit
inequality involving only the initial datum and the viscosity. -/
theorem regular3_of_initial_norm_test (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a)
    (hfit : ‖criticalL2Representative a‖ ^ 4 / (8 * Real.pi ^ 2 * ν ^ 5) <
      1 / (16 * (galerkinEnstrophyConstant / ν ^ 3 + 1) * (physicalDissipation a + 1) ^ 2)) :
    Native.Regular3 ν a := by
  have hR : 0 ≤ physicalDissipation a :=
    MeasureTheory.integral_nonneg (gradientSquareDensity_nonneg a)
  exact regular3_of_cutoff_lt_localWindow ν (physicalDissipation a) hν hR a ha le_rfl hfit

theorem normalizedPeak_lt_top_iff_before {d : ℕ} {modes : ℕ → Finset (Mode d)}
    {c : Family d} {charge : ℝ → ℝ} {τ : ℝ≥0∞}
    (w : WindowInputs modes c charge τ) {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    normalizedPeak modes c ν H < ⊤ ↔ ENNReal.ofReal H < τ := by
  have hfactor : 0 < Real.sqrt H / (ν * Real.sqrt ν) :=
    div_pos (Real.sqrt_pos.2 hH) (mul_pos hν (Real.sqrt_pos.2 hν))
  unfold normalizedPeak
  constructor
  · intro h
    apply (liminf_peak_lt_top_iff_before w H hH.le).mp
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr hfactor).ne'
  · intro h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((liminf_peak_lt_top_iff_before w H hH.le).mpr h)

/-- The peak is infinite also when the observation window ends exactly at the lifetime. -/
theorem normalizedPeak_eq_top_iff_lifetime_le {d : ℕ}
    {modes : ℕ → Finset (Mode d)} {c : Family d} {charge : ℝ → ℝ} {τ : ℝ≥0∞}
    (w : WindowInputs modes c charge τ) {ν H : ℝ} (hν : 0 < ν) (hH : 0 < H) :
    normalizedPeak modes c ν H = ⊤ ↔ τ ≤ ENNReal.ofReal H := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hbefore
    exact ((normalizedPeak_lt_top_iff_before w hν hH).mpr hbefore).ne h
  · intro hle
    by_contra hne
    exact (not_lt_of_ge hle) ((normalizedPeak_lt_top_iff_before w hν hH).mp
      (lt_top_iff_ne_top.mpr hne))

/-- Each integer horizon has its own peak. No bound independent of the horizon is required. -/
def NormalizedFourierFinite {d : ℕ} (modes : ℕ → Finset (Mode d)) (c : Family d)
    (ν : ℝ) : Prop :=
  ∀ n : ℕ, normalizedPeak modes c ν ((n : ℝ) + 1) < ⊤

theorem normalizedFourierFinite_iff_fourierFinite {d : ℕ}
    {modes : ℕ → Finset (Mode d)} {c : Family d} {charge : ℝ → ℝ} {τ : ℝ≥0∞}
    (w : WindowInputs modes c charge τ) {ν : ℝ} (hν : 0 < ν) :
    NormalizedFourierFinite modes c ν ↔ FourierFinite modes c := by
  have each (n : ℕ) : normalizedPeak modes c ν ((n : ℝ) + 1) < ⊤ ↔
      PeakBound modes c ((n : ℝ) + 1) :=
    (normalizedPeak_lt_top_iff_before (H := (n : ℝ) + 1) w hν (by positivity)).trans
      (peakBound_iff_before w ((n : ℝ) + 1) (by positivity)).symm
  exact ⟨fun h n => (each n).mp (h n), fun h n => (each n).mpr (h n)⟩

/-- A single positive window reaching the native QFB cutoff suffices.
The approximation input is only imposed on compact preterminal windows. -/
theorem regular3_iff_normalizedPeak_of_cutoff_le (ν : ℝ) (hν : 0 < ν)
    (a : Field) (ha : SmoothSigmaZero a) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (front : MaximalClassicalFront ν a u p τ)
    (approximation : SmoothWindowApproximation ν hν a ha u τ)
    (H : ℝ) (hH : 0 < H) (hcut : QuasiFeffermanB.cutoff (criticalL2Representative a) ν ≤ H) :
    Native.Regular3 ν a ↔ normalizedPeak cutoffModes (canonicalCoefficients ν hν a ha) ν H < ⊤ := by
  have hwindow := normalizedPeak_lt_top_iff_before
    (canonicalWindowInputs ν hν a ha u p τ front approximation) hν hH
  constructor
  · intro hreg
    apply hwindow.mpr
    rw [(Native.regular3_iff_lifetime_top ν hν a u p τ front).mp hreg]
    exact ENNReal.ofReal_lt_top
  · intro hpeak
    have hstrict := (ENNReal.ofReal_le_ofReal hcut).trans_lt (hwindow.mp hpeak)
    obtain ⟨_, U, P, hg, _⟩ :=
      maximal_classical_front_global_of_strict_cutoff ν a u p τ hν front hstrict
    exact ⟨U, P, hg⟩

/-- The periodic column of the Fourier test, on the native smooth admissibles. -/
def NormalizedPeriodicCoverage (ν : ℝ) (hν : 0 < ν) : Prop :=
  ∀ (a : Field) (ha : SmoothSigmaZero a),
    NormalizedFourierFinite cutoffModes (canonicalCoefficients ν hν a ha) ν

theorem nseB_iff_normalizedPeriodicCoverage (ν : ℝ) (hν : 0 < ν)
    (approximation : ∀ (a : Field) (ha : SmoothSigmaZero a),
      ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p τ ∧
        SmoothWindowApproximation ν hν a ha u τ) :
    EhrenfestObstruction.NSE_B ν ↔ NormalizedPeriodicCoverage ν hν := by
  have each (a : Field) (ha : SmoothSigmaZero a) : Native.Regular3 ν a ↔
      NormalizedFourierFinite cutoffModes (canonicalCoefficients ν hν a ha) ν := by
    obtain ⟨τ, u, p, front, est⟩ := approximation a ha
    exact (regular3_iff_canonicalFourierFinite ν hν a ha u p τ front est).trans
      (normalizedFourierFinite_iff_fourierFinite
        (canonicalWindowInputs ν hν a ha u p τ front est) hν).symm
  exact ⟨fun h a ha => (each a ha).mp (h a ha), fun h a ha => (each a ha).mpr (h a ha)⟩

/-- The two universal tests agree exactly under the native obstruction transfer.
All three analytic inputs occur as theorem arguments. -/
theorem sampled_iff_normalizedPeriodic_iff_transfer (ν : ℝ) (hν : 0 < ν)
    (domains : NSEABReduction.ExpandingBoxCriterion ν) (sampling : Boxes.SamplingInputs ν)
    (approximation : ∀ (a : Field) (ha : SmoothSigmaZero a),
      ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p τ ∧
        SmoothWindowApproximation ν hν a ha u τ) :
    ((∀ a : R3Ehrenfest.SmoothDatum, Boxes.SampledFourierFinite ν (Boxes.datumTransform a)) ↔
      NormalizedPeriodicCoverage ν hν) ↔
      (NSEABReduction.WholeSpaceObstruction ν ↔ NSEABReduction.PeriodicObstruction ν) := by
  have hA := Boxes.nseA_iff_sampledFourierCoverage domains sampling
  have hB := nseB_iff_normalizedPeriodicCoverage ν hν approximation
  have ht := NSEABReduction.equivalence_iff_obstruction_transfer ν hν
  exact ⟨fun h => ht.mp (hA.trans (h.trans hB.symm)),
    fun h => hA.symm.trans ((ht.mpr h).trans hB)⟩

end
end ModifiedNSE
