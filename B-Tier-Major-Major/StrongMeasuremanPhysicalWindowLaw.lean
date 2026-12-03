import StrongMeasuremanPhysicalFamily
import StrongMeasuremanFixedTrace

/-! # The finite physical window as a measurable lifetime event

An exact M7 window includes the closed time slab and an ordinary front
extending past its endpoint. The original datum therefore belongs precisely
when its maximal classical lifetime lies strictly beyond that endpoint. -/

namespace StrongMeasureman.PhysicalFamily

open Set MeasureTheory Measureman SingularClosure TorusGaussian
open MethbokeAddon.WeakFouriermanB MethbokeAddon.EhrenfestObstruction
open scoped ENNReal

noncomputable section
set_option autoImplicit false

/-- The selected finite-window trace contains precisely those data whose
maximal classical lifetime extends past the closed window endpoint. -/
theorem mem_window_iff_lt_lifetime {ν : ℝ} (hν : 0 < ν) (n : ℕ) (a : SmoothDatum)
    {u : Velocity} {p : Pressure} {τ : ℝ≥0∞} (F : MaximalClassicalFront ν a.val u p τ) :
    a ∈ (windows hν).admitted n ↔ ENNReal.ofReal (horizon n) < τ := by
  constructor
  · rintro ⟨w, hw⟩
    change w.datum = a at hw
    have H : InitialClassicalFront ν w.endTime a.val w.velocity w.pressure := hw ▸ w.front
    have hT := (horizon_pos n).trans w.extendsWindow
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (horizon_pos n).le).mpr w.extendsWindow).trans_le
      (F.no_extension w.endTime w.velocity w.pressure hT H)
  · intro ht
    obtain ⟨S, _, hnS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp ht
    have hnS' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (horizon_pos n).le).mp hnS
    exact ⟨ofFront hν n a (F.finite_front S ((horizon_pos n).trans hnS') hSτ) hnS', rfl⟩

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

/-- The physical trace event on smooth field codes is a superlevel set of
their own measurable maximal lifetime. -/
theorem codeWindow_eq_lifetime (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    periodicCodeDatum ⁻¹' (windows hν).admitted n =
      {z | ENNReal.ofReal (horizon n) < lifetime ν hν z} := by
  ext z
  obtain ⟨u, p, F⟩ := (smooth_datum_maximal_classical_front_exists ν hν
    (periodicCodeDatum z).val (periodicCodeDatum z).property).choose_spec
  exact mem_window_iff_lt_lifetime hν n (periodicCodeDatum z) F

theorem measurableSet_codeWindow (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    MeasurableSet (periodicCodeDatum ⁻¹' (windows hν).admitted n) := by
  rw [codeWindow_eq_lifetime]
  exact measurableSet_lt measurable_const (measurable_lifetime ν hν)

/-- Measurability pulls back to the original independent Gaussian coordinates. -/
theorem measurableSet_sampleWindow (ν : ℝ) (hν : 0 < ν) (n : ℕ) :
    MeasurableSet (TorusGaussian.datum ⁻¹' (windows hν).admitted n) :=
  (measurableSet_codeWindow ν hν n).preimage measurable_synthesis

/-- Sampling the physically certified family gives the intersection of its finite-window events. -/
theorem sample_event_eq_iInter {Ω : Type*} (ν : ℝ) (hν : 0 < ν)
    (f : Ω → periodicSmoothData 3) :
    f ⁻¹' (torusTraceEvent (trace (hν := hν)) periodicCodeDatum) =
      ⋂ n, f ⁻¹' (periodicCodeDatum ⁻¹' (windows hν).admitted n) := by
  change f ⁻¹' (periodicCodeDatum ⁻¹' range (trace (hν := hν))) = _
  rw [range_trace_eq_iInter, preimage_iInter, preimage_iInter]

/-- The probability of failing global admission is the supremum of the finite-window
failure probabilities for this same family and sampling map. -/
theorem sample_failure_eq_iSup {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : ℝ) (hν : 0 < ν) (f : Ω → periodicSmoothData 3) :
    μ ((f ⁻¹' (torusTraceEvent (trace (hν := hν)) periodicCodeDatum))ᶜ) =
      ⨆ n, μ ((f ⁻¹' (periodicCodeDatum ⁻¹' (windows hν).admitted n))ᶜ) := by
  rw [sample_event_eq_iInter, compl_iInter]
  apply Monotone.measure_iUnion
  exact fun _ _ hij _ hx hmem => hx ((windows hν).admitted_antitone hij hmem)

/-- Full global admission is equivalent to full admission at every integer horizon.
The sampling map can be defined on any probability space. -/
theorem sample_full_iff_all_windows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ν : ℝ) (hν : 0 < ν) (f : Ω → periodicSmoothData 3)
    (hf : Measurable f) :
    μ (f ⁻¹' (torusTraceEvent (trace (hν := hν)) periodicCodeDatum)) = 1 ↔
      ∀ n, μ (f ⁻¹' (periodicCodeDatum ⁻¹' (windows hν).admitted n)) = 1 := by
  let A (n : ℕ) := f ⁻¹' (periodicCodeDatum ⁻¹' (windows hν).admitted n)
  have ant : Antitone A := fun _ _ hij _ hx => (windows hν).admitted_antitone hij hx
  have hm (n : ℕ) : MeasurableSet (A n) := hf (measurableSet_codeWindow ν hν n)
  rw [sample_event_eq_iInter]
  change μ (⋂ n, A n) = 1 ↔ ∀ n, μ (A n) = 1
  constructor
  · intro h n
    exact le_antisymm prob_le_one (h ▸ measure_mono (iInter_subset A n))
  · intro h
    rw [ant.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩]
    simp [h]

end
end StrongMeasureman.PhysicalFamily
