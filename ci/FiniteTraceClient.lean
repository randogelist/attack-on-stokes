import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E1_Sections.MMSections
import StrongMeasuremanWindows

/-! E1's set-valued client interface when used alongside the measure-theoretic windows. -/

open Set StrongMeasureman StrongMeasureman.AllDimensions

variable {D : Type} (W : Windows.{0,0} D) (c : Cost W) (m k : Nat) (A : Set D)

example : Monotone (finiteTraces W c m) := finiteTraces_mono W c m
example : Antitone W.admitted := W.admitted_antitone
example (h : (W.admitted m : Set D).Finite) : (W.admitted m).Finite := h
example : (⋃ n, finiteTraces W c m n) = W.admitted m := finiteTraces_exhaust W c m

example (a : D) : a ∈ W.admitted m ↔ ∃ w, W.trace m w = a := Iff.rfl
example : finiteTraces W c m k ⊆ W.admitted m := fun _ ⟨w, hw, _⟩ => ⟨w, hw⟩
example : finiteTraces W c m k ∩ A = A ∩ finiteTraces W c m k := inter_comm _ _
example : W.admitted m ∪ A = A ∪ W.admitted m := union_comm _ _
example (a : D) : a ∈ A \ W.admitted m ↔ a ∈ A ∧ a ∉ W.admitted m := Iff.rfl

example : (⋃ n, finiteTraces W c m n) ∩ A = W.admitted m ∩ A := by
  rw [finiteTraces_exhaust]
