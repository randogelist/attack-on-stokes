import StrongMeasuremanFiniteSections
import XRegular.StrongMeasuremanBudget

/-! # The fixed-law periodic criterion on the native Galerkin actions

The same smooth datum supplies the spherical Galerkin path, QFB horizon, and
initial trace in the admission event. A sample-space map allows the law to be
given directly on fields or by Gaussian Fourier synthesis.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open AttackOnStokes.XRegular
open scoped ENNReal Topology

namespace StrongMeasureman

/-- Cutoff `n + 1` integrated to the original datum's own QFB waiting time. -/
noncomputable def torusBudgetAction (ν : ℝ) (hν : 0 < ν) (n : ℕ) (a : SmoothDatum) : ℝ≥0∞ :=
  action (torusDensity ν hν a) (torusQFBWindow ν a) n

/-- Divergence of the supremum forces eventual escape of the entire native sequence. -/
theorem torusBudgetAction_escape (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (hinf : (⨆ n, torusBudgetAction ν hν n a) = ∞) :
    Tendsto (fun n ↦ torusBudgetAction ν hν n a) atTop (𝓝 ∞) := by
  obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  have hH : 0 ≤ torusQFBWindow ν a :=
    QuasiFeffermanB.CUTOFF_NONNEG (criticalL2Representative a.val) hν
  have hlate : τ ≤ ENNReal.ofReal (torusQFBWindow ν a) := by
    apply le_of_not_gt
    intro hearly
    have hfin := (T3_SUP_ACTION_LT_TOP_IFF_BEFORE ν hν a u p τ F _ hH).mpr hearly
    exact (ne_of_lt hfin) hinf
  apply tendsto_order.mpr
  exact ⟨T3_ACTION_EVENTUALLY_EXCEEDS ν hν a u p τ F _ hH hlate,
    fun _ h ↦ False.elim (not_top_lt h)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On one fixed law, ordinary global regularity almost surely is equivalent
to tightness along some strictly increasing sequence of physical cutoffs. -/
theorem torus_regular_ae_iff_tight_subsequence (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : ℝ) (hν : 0 < ν) (datum : Ω → SmoothDatum)
    (hB : ∀ n, Measurable (torusBudgetAction ν hν n ∘ datum)) :
    (∀ᵐ s ∂μ, Regular3 ν (datum s).val) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong μ (fun n ↦ torusBudgetAction ν hν n ∘ datum) φ := by
  have heq : {s | ¬Regular3 ν (datum s).val} =
      {s | (⨆ n, torusBudgetAction ν hν n (datum s)) = ∞} := by
    ext s
    simp [T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (datum s), torusBudgetAction]
  rw [ae_iff, heq]
  exact infiniteBudget_null_iff_exists_tight_subsequence μ _ hB
    (fun s ↦ torusBudgetAction_escape ν hν (datum s))

/-- The selected global representatives must read out the sampled initial datum itself. -/
def torusTraceEvent {G : Type*} (trace : G → SmoothDatum) (datum : Ω → SmoothDatum) : Set Ω :=
  {s | ∃ g, trace g = datum s}

omit [MeasurableSpace Ω] in
private theorem regular_of_mem_traceEvent {G : Type*} {ν : ℝ} {trace : G → SmoothDatum}
    {datum : Ω → SmoothDatum} (hsound : ∀ g, Regular3 ν (trace g).val) {s : Ω}
    (hs : s ∈ torusTraceEvent trace datum) : Regular3 ν (datum s).val := by
  obtain ⟨g, hg⟩ := hs
  rw [← hg]
  exact hsound g

/-- SM-T10 with the actual native budget and the selected sound original-trace event. -/
theorem torus_admission_iff_finiteSection_coverage {G : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (trace : G → SmoothDatum)
    (hsound : ∀ g, Regular3 ν (trace g).val) :
    μ (torusTraceEvent trace datum) = 1 ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 0 < M ∧ 1 - ε ≤ μ.real
        (budgetSection (fun s ↦ ⨆ n, torusBudgetAction ν hν n (datum s)) M ∩
          torusTraceEvent trace datum) := by
  apply admission_iff_finiteSection_coverage
  intro s hs
  exact (T3_REGULAR_IFF_QFB_SUP_ACTION_LT_TOP ν hν (datum s)).mp
    (regular_of_mem_traceEvent hsound hs)

/-- SM-T09 reduces to a fixed-law tight sequence and the null original-trace
admission gap among the ordinary global solutions. -/
theorem torus_admission_iff_tight_and_null_gap {G : Type*}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (trace : G → SmoothDatum)
    (hsound : ∀ g, Regular3 ν (trace g).val)
    (hB : ∀ n, Measurable (torusBudgetAction ν hν n ∘ datum))
    (htrace : NullMeasurableSet (torusTraceEvent trace datum) μ) :
    μ (torusTraceEvent trace datum) = 1 ↔
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ tightAlong μ (fun n ↦ torusBudgetAction ν hν n ∘ datum) φ) ∧
        μ ({s | Regular3 ν (datum s).val} \ torusTraceEvent trace datum) = 0 := by
  have hfull : μ (torusTraceEvent trace datum) = 1 ↔ ∀ᵐ s ∂μ, s ∈ torusTraceEvent trace datum := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff₀ htrace).symm
  have hreg := torus_regular_ae_iff_tight_subsequence μ ν hν datum hB
  constructor
  · intro hm
    have ha := hfull.mp hm
    exact ⟨hreg.mp (ha.mono fun _ hs ↦ regular_of_mem_traceEvent hsound hs),
      measure_mono_null (fun _ hs ↦ hs.2) ((prob_compl_eq_zero_iff₀ htrace).mpr hm)⟩
  · rintro ⟨htight, hgap⟩
    apply hfull.mpr
    have hnogap : ∀ᵐ s ∂μ, s ∉ ({x | Regular3 ν (datum x).val} \ torusTraceEvent trace datum) := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hgap
    filter_upwards [hreg.mpr htight, hnogap] with s hregular hn
    by_contra h
    exact hn ⟨hregular, h⟩

#print axioms torusBudgetAction_escape
#print axioms torus_regular_ae_iff_tight_subsequence
#print axioms torus_admission_iff_finiteSection_coverage
#print axioms torus_admission_iff_tight_and_null_gap

end StrongMeasureman
