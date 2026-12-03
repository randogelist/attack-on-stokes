import StrongMeasuremanNullSets

/-! Null exceptional sets for sound admission through a trace map. -/

namespace StrongMeasureman.AllDimensions

/-- If almost every datum has a trace witness, soundness makes irregularity null.
The regular data that have no witness are also a null set. -/
theorem exceptions_of_conull_trace {D : Type u} {G : Type v} (I : NullIdeal D)
    (trace : G → D) (regular : D → Prop) (sound : ∀ w, regular (trace w))
    (full : I.Conull (fun a => ∃ w, trace w = a)) :
    I.null (fun a => ¬regular a) ∧ I.null (fun a => regular a ∧ ¬∃ w, trace w = a) := by
  constructor
  · apply I.subset _ full
    rintro a irregular ⟨w, rfl⟩
    exact irregular (sound w)
  · exact I.subset (fun _ gap => gap.2) full

end StrongMeasureman.AllDimensions
