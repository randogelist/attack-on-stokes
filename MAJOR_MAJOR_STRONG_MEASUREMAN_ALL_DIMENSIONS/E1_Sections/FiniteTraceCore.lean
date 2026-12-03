import MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.dependencies.ConditionalCore
import StrongMeasuremanWindowCore

/-! E1. Every datum admitted at a horizon has a witness of least cost.
Its successful finite budgets are exactly the natural numbers above that cost. -/

namespace StrongMeasureman.AllDimensions.TraceSections

variable {D : Type u} (W : Windows.{u,v} D)

abbrev Cost := ∀ m, W.Witness m → Nat

def within (c : Cost W) (m k : Nat) (a : D) : Prop :=
  ConditionalCore.traceWithin (W.trace m) (c m) k a

theorem mono (c : Cost W) (m : Nat) {i j : Nat} (hij : i ≤ j) {a : D} :
    within W c m i a → within W c m j a :=
  fun h => ConditionalCore.traceWithin_mono hij h

/-- Among all witnesses with the same trace, one attains the first successful budget. -/
theorem least_cost (c : Cost W) (m : Nat) {a : D} (ha : W.HasTrace m a) :
    ∃ w, W.trace m w = a ∧ ∀ k, within W c m k a ↔ c m w ≤ k := by
  let occurs (k : Nat) := ∃ w, W.trace m w = a ∧ c m w = k
  have least (k : Nat) : occurs k → ∃ j, occurs j ∧ ∀ l, occurs l → j ≤ l := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases earlier : ∃ l, l < k ∧ occurs l
      · obtain ⟨l, hlt, hl⟩ := earlier
        exact ih l hlt hl
      · exact ⟨k, hk, fun l hl => Nat.le_of_not_lt (fun hlt => earlier ⟨l, hlt, hl⟩)⟩
  obtain ⟨v, hv⟩ := ha
  obtain ⟨j, ⟨w, hw, hj⟩, hmin⟩ := least (c m v) ⟨v, hv, rfl⟩
  refine ⟨w, hw, fun k => ⟨?_, fun hk => ⟨w, hw, hk⟩⟩⟩
  rintro ⟨v', hv', hk⟩
  exact hj ▸ Nat.le_trans (hmin (c m v') ⟨v', hv', rfl⟩) hk

theorem exhaust (c : Cost W) (m : Nat) (a : D) :
    (∃ k, within W c m k a) ↔ W.HasTrace m a := by
  constructor
  · intro ⟨_, w, hw, _⟩
    exact ⟨w, hw⟩
  · intro ha
    obtain ⟨w, _, budgets⟩ := least_cost W c m ha
    exact ⟨c m w, (budgets _).mpr (Nat.le_refl _)⟩

end StrongMeasureman.AllDimensions.TraceSections
