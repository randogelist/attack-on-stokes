import StrongMeasuremanTorus
import StrongMeasuremanTraceMeasurability

/-! # Soundness and the regular admission gap for a selected global trace

The readout is supplied by the selected global witness space. Soundness uses
classical fronts of the very same datum at unbounded horizons. The gap theorem
uses a comparison with that witness space and keeps every finite-window lift
as an explicit hypothesis.
-/

open Filter Set MeasureTheory SingularClosure
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular
set_option autoImplicit false
open scoped ENNReal

namespace StrongMeasureman.SelectedTrace

/-- Original-trace classical fronts of unbounded duration imply ordinary global
regularity of that datum, by maximality of its native classical lifetime. -/
theorem regular_of_fronts (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum)
    (fronts : ∀ n : ℕ, ∃ u p, InitialClassicalFront ν ((n:ℝ)+1) a.val u p) :
    Regular3 ν a.val := by
  obtain ⟨τ,u,p,F⟩ := smooth_datum_maximal_classical_front_exists ν hν a.val a.property
  apply (regular3_iff_lifetime_top ν hν a.val u p τ F).mpr
  by_contra ht
  obtain ⟨n,hn⟩ := exists_nat_gt τ.toReal
  obtain ⟨v,q,hf⟩ := fronts n
  have h := F.no_extension ((n:ℝ)+1) v q (by positivity) hf
  have grow : τ < ENNReal.ofReal ((n:ℝ)+1) := by
    calc
      τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal ht).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)
  exact (not_lt_of_ge h) grow

variable {G Ω : Type*} [MeasurableSpace Ω]

/-- The gap for the selected global readout is null exactly when every finite
window misses only a null set of ordinary regular data. For a selected global realization, `Windows.range_global_eq_iInter` supplies
the trace-image identity used below. -/
theorem null_gap_iff_windows (μ : Measure Ω) (ν : ℝ) (datum : Ω → SmoothDatum)
    (trace : G → SmoothDatum) (admitted : ℕ → Set SmoothDatum)
    (range_windows : range trace = ⋂ n, admitted n) :
    μ ({s | Regular3 ν (datum s).val} \ torusTraceEvent trace datum) = 0 ↔
      ∀ n, μ ({s | Regular3 ν (datum s).val} \ (datum ⁻¹' admitted n)) = 0 := by
  classical
  have range_eq : torusTraceEvent trace datum = ⋂ n, datum ⁻¹' admitted n := by
    change datum ⁻¹' range trace = _
    rw [range_windows, preimage_iInter]
  rw [range_eq, sdiff_iInter]
  exact measure_iUnion_null_iff

/-- Sufficient local hypotheses for the admission half of SM-T09. Soundness,
completed-law trace measurability and the null lift gap refer to the same global
trace, law and sampling map. -/
theorem admission_inputs {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace G] [StandardBorelSpace G]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν)
    (datum : Ω → SmoothDatum) (trace : G → SmoothDatum) (admitted : ℕ → Set SmoothDatum)
    (range_windows : range trace = ⋂ n, admitted n)
    (fronts : ∀ g (n : ℕ), ∃ u p, InitialClassicalFront ν ((n:ℝ)+1) (trace g).val u p)
    (code : SmoothDatum → Y) (hinj : Function.Injective code)
    (ht : Measurable (code ∘ trace)) (hd : Measurable (code ∘ datum))
    (window_gap : ∀ n, μ ({s | Regular3 ν (datum s).val} \ (datum ⁻¹' admitted n)) = 0) :
    (∀ g, Regular3 ν (trace g).val) ∧ NullMeasurableSet (torusTraceEvent trace datum) μ ∧
      μ ({s | Regular3 ν (datum s).val} \ torusTraceEvent trace datum) = 0 :=
  ⟨fun g => regular_of_fronts ν hν _ (fronts g),
   StrongMeasureman.traceEvent_nullMeasurableSet μ code hinj trace datum ht hd,
   (null_gap_iff_windows μ ν datum trace admitted range_windows).mpr window_gap⟩

#print axioms regular_of_fronts
#print axioms null_gap_iff_windows
#print axioms admission_inputs
end StrongMeasureman.SelectedTrace
