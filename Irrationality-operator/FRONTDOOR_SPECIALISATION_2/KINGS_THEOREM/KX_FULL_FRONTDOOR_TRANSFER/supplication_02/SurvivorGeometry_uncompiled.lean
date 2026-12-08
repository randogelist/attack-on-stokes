import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_FULL_FRONTDOOR_TRANSFER.supplication_01.RootReceiver_uncompiled

/-! Prepared conditional construction; no native verification is claimed. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

/-- Additional geometric conclusions on the same exceptional-set complement.
They are not silently added to the already frozen KINGS_THEOREM_TARGET. -/
def SurvivorGeometry (b : ℕ) (E : Set ℝ) : Prop :=
  (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
    Cardinal.mk {x : ℝ // x ∈ NumberTheory.Frontdoor.H b σ \ E} = Cardinal.continuum ∧
    dimH (NumberTheory.Frontdoor.H b σ \ E) = ENNReal.ofReal σ) ∧
  (∀ σ τ : ℝ, 0 ≤ σ → σ < τ → τ ≤ 1 →
    NumberTheory.Frontdoor.H b σ \ E ⊂ NumberTheory.Frontdoor.H b τ \ E) ∧
  (∀ σ : ℝ, 0 < σ → σ < 1 →
    MeasureTheory.Measure.hausdorffMeasure σ (NumberTheory.Frontdoor.H b σ \ E) =
      MeasureTheory.Measure.hausdorffMeasure σ (NumberTheory.Frontdoor.H b σ))

/-- Optional geometric corollary obligation, distinct from the main closure. -/
def CountableRemovalGeometry : Prop :=
  ∀ b : ℕ, 2 ≤ b → NumberTheory.Frontdoor.Statement b →
    ∀ E : Set ℝ, E.Countable → E ⊆ NumberTheory.Frontdoor.H b 1 →
      SurvivorGeometry b E

end NumberTheory.FrontdoorSpecialisation2.Kings
