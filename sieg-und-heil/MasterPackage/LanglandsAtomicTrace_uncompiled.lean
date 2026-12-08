import MasterPackage.LanglandsResolventArithmetic_uncompiled
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology

namespace MasterPackage.LanglandsAtomicTrace

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsSpectralMeasure
open LanglandsResolventArithmetic

/-!
SOURCE PREPARED / UNCOMPILED.

Identify the complete critical trace with the counting measure of all
multiplicity copies, not just its individual atom masses. Countability
comes from the nonzero entire completed function; no enumeration or
new atomicity provider is assumed. The full divisor readout agrees
under conservation.
-/

def criticalZeroOrdinates (D : PoissonLelong.Datum) : Set ℝ :=
  {t | D.F (Complex.mk 0 t) = 0}

theorem completedZeros_countable
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    Set.Countable {z : ℂ | D.F z = 0} := by
  have ha : AnalyticOnNhd ℂ D.F (Set.univ : Set ℂ) :=
    fun z _ => A.entire.analyticAt z
  have hn : {z : ℂ | D.F z ≠ 0} ∈ Filter.codiscreteWithin (Set.univ : Set ℂ) := by
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with he | hne
    · obtain ⟨z, hz⟩ := A.nonzero
      exact False.elim (hz (he (Set.mem_univ z)))
    · exact hne
  let K : ℕ → Set ℂ := fun n => Metric.closedBall 0 (n : ℝ)
  have hc : ∀ n : ℕ, (K n \ {z : ℂ | D.F z ≠ 0}).Countable := by
    intro n
    have hk : IsCompact (K n) := isCompact_closedBall _ _
    have hs : {z : ℂ | D.F z ≠ 0} ∈ Filter.codiscreteWithin (K n) :=
      (Filter.codiscreteWithin_mono (Set.subset_univ (K n))) hn
    exact (hk.finite_sdiff_of_mem_codiscreteWithin hs).countable
  apply (Set.countable_iUnion hc).mono
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change z ∈ K n ∧ ¬ D.F z ≠ 0
  exact ⟨by simpa [K, Metric.mem_closedBall, dist_zero_right] using hn,
    fun h => h hz⟩

theorem criticalZeroOrdinates_countable
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    (criticalZeroOrdinates D).Countable := by
  change ((fun t : ℝ => Complex.mk 0 t) ⁻¹' {z : ℂ | D.F z = 0}).Countable
  exact (completedZeros_countable D A).preimage
    (fun x y h => congrArg Complex.im h)

theorem criticalZeroOrdinates_measurable
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    MeasurableSet (criticalZeroOrdinates D) :=
  (criticalZeroOrdinates_countable D A).measurableSet

theorem copy_ordinate_is_zero
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (i : ZeroCopy D) : i.1 ∈ criticalZeroOrdinates D :=
  (A.multiplicity_exact _).mpr (lt_of_le_of_lt (Nat.zero_le _) i.2.isLt)

theorem criticalTrace_conull
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    criticalTraceMeasure D (criticalZeroOrdinates D)ᶜ = 0 := by
  have hm := (criticalZeroOrdinates_measurable D A).compl
  unfold criticalTraceMeasure
  rw [Measure.map_apply measurable_snd hm, Measure.restrict_apply (measurable_snd hm)]
  have hs : Prod.snd ⁻¹' (criticalZeroOrdinates D)ᶜ ∩
      {p : PoissonLelong.Plane | p.1 = 0} ⊆ PoissonLelong.offZero D := by
    intro p hp
    rcases hp with ⟨ht, hb⟩
    change p.1 = 0 at hb
    change D.F (Complex.mk 0 p.2) ≠ 0 at ht
    change D.F (Complex.mk p.1 p.2) ≠ 0
    simpa only [hb] using ht
  exact le_antisymm ((measure_mono hs).trans_eq A.offzero_null) zero_le

/-- Each multiplicity copy contributes one Dirac atom. No single-vector
spectral probability measure is substituted for this counting measure. -/
def copyCountingMeasure (D : PoissonLelong.Datum) : Measure ℝ :=
  Measure.sum (fun i : ZeroCopy D => Measure.dirac i.1)

theorem copyCountingMeasure_conull
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    copyCountingMeasure D (criticalZeroOrdinates D)ᶜ = 0 := by
  classical
  rw [copyCountingMeasure, Measure.sum_apply _ (criticalZeroOrdinates_measurable D A).compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  have hi := copy_ordinate_is_zero D A i
  simp [Measure.dirac_apply, Set.indicator, hi]

theorem copyCountingMeasure_singleton
    (D : PoissonLelong.Datum) (t : ℝ) :
    copyCountingMeasure D {t} = (D.multiplicity (Complex.mk 0 t) : ℝ≥0∞) := by
  classical
  rw [copyCountingMeasure, Measure.sum_apply _ (MeasurableSet.singleton t),
    ENNReal.tsum_sigma']
  rw [tsum_eq_single t]
  · simp [Measure.dirac_apply, tsum_fintype]
  · intro s hs
    simp [Measure.dirac_apply, Set.indicator, hs]

/-- Countable support plus matching singleton masses determines the entire
measure, even when the total mass is infinite. -/
theorem measures_eq_of_countable_conull
    (μ ν : Measure ℝ) (Z : Set ℝ) (hc : Z.Countable)
    (hμ : μ Zᶜ = 0) (hν : ν Zᶜ = 0)
    (ha : ∀ t : ℝ, μ {t} = ν {t}) : μ = ν := by
  apply Measure.ext
  intro s _hs
  have hcs : (s ∩ Z).Countable := hc.mono Set.inter_subset_right
  have he (m : Measure ℝ) :
      m (s ∩ Z) = ∑' t : ↥(s ∩ Z), m {(t : ℝ)} := by
    simpa using
      (tsum_measure_preimage_singleton (μ := m) (f := id) hcs
        (fun t _ => measurable_id (MeasurableSet.singleton t))).symm
  calc
    μ s = μ (s ∩ Z) := (measure_inter_conull hμ).symm
    _ = ∑' t : ↥(s ∩ Z), μ {(t : ℝ)} := he μ
    _ = ∑' t : ↥(s ∩ Z), ν {(t : ℝ)} := tsum_congr fun t => ha t
    _ = ν (s ∩ Z) := (he ν).symm
    _ = ν s := measure_inter_conull hν

theorem CRITICAL_TRACE_EQ_COPY_COUNTING
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D) :
    criticalTraceMeasure D = copyCountingMeasure D :=
  measures_eq_of_countable_conull _ _ (criticalZeroOrdinates D)
    (criticalZeroOrdinates_countable D A)
    (criticalTrace_conull D A) (copyCountingMeasure_conull D A)
    (fun t => (criticalTrace_singleton_multiplicity D A t).trans
      (copyCountingMeasure_singleton D t).symm)

theorem FULL_ORDINATE_EQ_COPY_COUNTING
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D) :
    fullOrdinateMeasure D = copyCountingMeasure D :=
  (criticalTrace_eq_fullOrdinate_of_conservation D A h).symm.trans
    (CRITICAL_TRACE_EQ_COPY_COUNTING D A)

/-- Actual unconditional sum of critical-copy test values whenever the test
is integrable for the critical trace. This is stronger than an atom formula. -/
theorem HAS_SUM_CRITICAL_COPY_VALUES
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (f : ℝ → ℝ) (hf : Integrable f (criticalTraceMeasure D)) :
    HasSum (fun i : ZeroCopy D => f i.1)
      (∫ t : ℝ, f t ∂(criticalTraceMeasure D)) := by
  rw [CRITICAL_TRACE_EQ_COPY_COUNTING D A] at hf ⊢
  change Integrable f (Measure.sum (fun i : ZeroCopy D => Measure.dirac i.1)) at hf
  change HasSum (fun i : ZeroCopy D => f i.1)
    (∫ t : ℝ, f t ∂(Measure.sum (fun i : ZeroCopy D => Measure.dirac i.1)))
  simpa only [integral_dirac] using hasSum_integral_measure hf

theorem HAS_SUM_FULL_COPY_VALUES
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (h : PoissonLelong.SpectralConservation D)
    (f : ℝ → ℝ) (hf : Integrable f (fullOrdinateMeasure D)) :
    HasSum (fun i : ZeroCopy D => f i.1)
      (∫ t : ℝ, f t ∂(fullOrdinateMeasure D)) := by
  rw [← criticalTrace_eq_fullOrdinate_of_conservation D A h] at hf ⊢
  exact HAS_SUM_CRITICAL_COPY_VALUES D A f hf

theorem HAS_SUM_POISSON_WEIGHTS
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B) :
    HasSum (fun i : ZeroCopy D => criticalResolventWeight B i.1)
      (criticalResolvent D B) :=
  HAS_SUM_CRITICAL_COPY_VALUES D A (criticalResolventWeight B) H.critical_integrable

theorem HAS_SUM_POISSON_WEIGHTS_TO_ARITHMETIC
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (i : C.langlandsFamily.Datum) :
    HasSum (fun j : ZeroCopy (M.globalAdapter.data i) =>
      criticalResolventWeight (M.weightedReadout.anchor i) j.1)
      (M.weightedReadout.arithmeticLimit i) := by
  rw [AHVRPNT_WEIGHTED_READOUT_EXACT M.weightedReadout i]
  exact HAS_SUM_POISSON_WEIGHTS (M.globalAdapter.data i) (M.globalAdapter.analytic i)
    (M.weightedReadout.anchor i) (M.weightedReadout.decomposition i)

end MasterPackage.LanglandsAtomicTrace

#print axioms MasterPackage.LanglandsAtomicTrace.completedZeros_countable
#print axioms MasterPackage.LanglandsAtomicTrace.CRITICAL_TRACE_EQ_COPY_COUNTING
#print axioms MasterPackage.LanglandsAtomicTrace.HAS_SUM_POISSON_WEIGHTS_TO_ARITHMETIC
