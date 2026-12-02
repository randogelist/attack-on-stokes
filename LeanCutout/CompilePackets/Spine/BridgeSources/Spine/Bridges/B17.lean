import Spine.Bridges.Prelude
import Spine.M09.RegularRetraction

/-! # B17 · Universal critical witness coverage

Implementation brief: Spine/bridges/B17.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B17

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

/-- Open native coverage at a fixed positive viscosity and finite horizon.
A and its smooth subset refer to the chosen domain and dimension. -/
def conclusion {A W X : Type*} (d : ℕ) (smooth : Set A)
    (strict budget twoDimensional : A → W → Prop) (decode : W → X)
    (initial : X → A) (nativeSolution : X → Prop) : Prop :=
  (3 ≤ d → ∀ a ∈ smooth, ∃ w, (strict a w ∨ budget a w) ∧
    initial (decode w) = a ∧ nativeSolution (decode w)) ∧
  (d = 2 → ∀ a ∈ smooth, ∃ w, twoDimensional a w ∧
    initial (decode w) = a ∧ nativeSolution (decode w))

/-- At dimensions in scope, any proved exact-witness coverage gives a same-datum native solution. -/
theorem nativeExistence_of_coverage {A W X : Type*} {d : ℕ} (hd : 2 ≤ d) {smooth : Set A}
    {strict budget twoDimensional : A → W → Prop} {decode : W → X}
    {initial : X → A} {nativeSolution : X → Prop}
    (coverage : conclusion d smooth strict budget twoDimensional decode initial nativeSolution) :
    ∀ a ∈ smooth, ∃ u, initial u = a ∧ nativeSolution u := by
  intro a ha
  by_cases h : d = 2
  · obtain ⟨w, _, hread⟩ := coverage.2 h a ha
    exact ⟨decode w, hread⟩
  · have h3 : 3 ≤ d := by omega
    obtain ⟨w, _, hread⟩ := coverage.1 h3 a ha
    exact ⟨decode w, hread⟩

end

end AttackOnStokes.Bridges.B17
