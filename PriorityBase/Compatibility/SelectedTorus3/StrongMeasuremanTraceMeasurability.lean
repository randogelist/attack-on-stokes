import MeasuremanAnalyticEvents

/-! Completed-law measurability for selected trace images and their pullbacks
to a sampling space. The datum itself may have no chosen topology when it
admits an injective measurable-coordinate description. -/

namespace StrongMeasureman

open MeasureTheory Set

section

variable {G Y : Type*} [MeasurableSpace G] [StandardBorelSpace G]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- A measurable restriction of the witness parameters has trace image
measurable for the completion of every finite law on the data. -/
theorem selectedTraceImage_nullMeasurableSet
    (μ : Measure Y) [IsFiniteMeasure μ] {selected : Set G}
    (hs : MeasurableSet selected) {trace : G → Y} (ht : Measurable trace) :
    NullMeasurableSet (trace '' selected) μ :=
  Measureman.analytic_nullMeasurableSet (hs.analyticSet_image ht) μ

/-- In particular, the range of a measurable readout from a standard Borel
space of already selected representatives is measurable for the completed law. -/
theorem traceRange_nullMeasurableSet (μ : Measure Y) [IsFiniteMeasure μ]
    {trace : G → Y} (ht : Measurable trace) : NullMeasurableSet (range trace) μ := by
  simpa only [image_univ] using selectedTraceImage_nullMeasurableSet μ MeasurableSet.univ ht

variable {Ω D : Type*} [MeasurableSpace Ω]

/-- The selected original-trace event is measurable in the completion of the
sampling law. Only the two coded maps need to be measurable. Injectivity
ensures that equality in the code recovers the actual input datum. -/
theorem selectedTraceEvent_nullMeasurableSet
    (μ : Measure Ω) [IsFiniteMeasure μ] (code : D → Y) (hinj : Function.Injective code)
    (trace : G → D) (datum : Ω → D) {selected : Set G} (hs : MeasurableSet selected)
    (ht : Measurable (code ∘ trace)) (hd : Measurable (code ∘ datum)) :
    NullMeasurableSet {s | ∃ g ∈ selected, trace g = datum s} μ := by
  have he : {s | ∃ g ∈ selected, trace g = datum s} =
      (code ∘ datum) ⁻¹' ((code ∘ trace) '' selected) := by
    ext s
    constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨g, hg, congrArg code h⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨g, hg, hinj h⟩
  rw [he]
  exact (selectedTraceImage_nullMeasurableSet (μ.map (code ∘ datum)) hs ht).preimage
    ⟨hd, Measure.AbsolutelyContinuous.rfl⟩

/-- This is the completed-measurability premise of the periodic admission
criterion when the witness type already consists of the selected representatives. -/
theorem traceEvent_nullMeasurableSet
    (μ : Measure Ω) [IsFiniteMeasure μ] (code : D → Y) (hinj : Function.Injective code)
    (trace : G → D) (datum : Ω → D)
    (ht : Measurable (code ∘ trace)) (hd : Measurable (code ∘ datum)) :
    NullMeasurableSet {s | ∃ g, trace g = datum s} μ := by
  simpa using selectedTraceEvent_nullMeasurableSet μ code hinj trace datum MeasurableSet.univ ht hd

/-- A countable atlas may use a different standard Borel parameter space and
a measurable admission condition in each chart. All charts use the same
sampling law and identify the same original datum. -/
theorem chartedTraceEvent_nullMeasurableSet
    {ι : Type*} [Countable ι] {P : ι → Type*}
    [∀ i, MeasurableSpace (P i)] [∀ i, StandardBorelSpace (P i)]
    (μ : Measure Ω) [IsFiniteMeasure μ] (code : D → Y) (hinj : Function.Injective code)
    (trace : ∀ i, P i → D) (datum : Ω → D) (selected : ∀ i, Set (P i))
    (hs : ∀ i, MeasurableSet (selected i)) (ht : ∀ i, Measurable (code ∘ trace i))
    (hd : Measurable (code ∘ datum)) :
    NullMeasurableSet {s | ∃ i, ∃ g ∈ selected i, trace i g = datum s} μ := by
  have he : {s | ∃ i, ∃ g ∈ selected i, trace i g = datum s} =
      ⋃ i, {s | ∃ g ∈ selected i, trace i g = datum s} := by
    ext s
    simp
  rw [he]
  exact NullMeasurableSet.iUnion fun i =>
    selectedTraceEvent_nullMeasurableSet μ code hinj (trace i) datum (hs i) (ht i) hd

end
end StrongMeasureman

#print axioms StrongMeasureman.selectedTraceImage_nullMeasurableSet
#print axioms StrongMeasureman.traceRange_nullMeasurableSet
#print axioms StrongMeasureman.selectedTraceEvent_nullMeasurableSet
#print axioms StrongMeasureman.traceEvent_nullMeasurableSet
#print axioms StrongMeasureman.chartedTraceEvent_nullMeasurableSet
