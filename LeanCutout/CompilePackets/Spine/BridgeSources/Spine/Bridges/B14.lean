import Spine.Bridges.Prelude
import Spine.Bridges.B13

/-! # B14 · Layered strict admission

Implementation brief: Spine/bridges/B14.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B14

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

def conclusion (Ψ cost : ℝ → ℝ) (T : ℝ) : Prop :=
  let average := fun ε : ℝ => (∫ s in (0 : ℝ)..ε, Ψ s) / ε
  0 < T → Ψ 0 = 1 → ContinuousWithinAt Ψ (Set.Ici 0) 0 →
    IntegrableOn Ψ (Set.Icc (0 : ℝ) T) → (∀ t ∈ Set.Ioc (0 : ℝ) T, Ψ t < 1) →
    IntegrableOn cost (Set.Ici (0 : ℝ)) → (∀ t ≥ 0, 0 ≤ cost t) →
    (∀ ε ∈ Set.Ioc (0 : ℝ) T, average ε < 1) ∧
    Filter.Tendsto average (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
    ∀ ε ∈ Set.Ioc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..ε, ∫ t in Set.Ici s, cost t) / ε =
        ∫ t in Set.Ici (0 : ℝ), min 1 (t / ε) * cost t

end

end AttackOnStokes.Bridges.B14
