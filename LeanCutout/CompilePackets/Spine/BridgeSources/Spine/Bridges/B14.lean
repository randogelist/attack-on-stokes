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

/-- Equality in the initial budget still gives pointwise strictness wherever the paid
dissipation is positive. This supplies the strictness input used by the layer average. -/
theorem strictGauge_of_paid (D paid : ℝ → ℝ) {r T : ℝ} (hr : 0 < r)
    (initial : D 0 = r ^ 2)
    (law : ∀ t ∈ Set.Ioc (0 : ℝ) T, D t + paid t ≤ D 0)
    (paidPositive : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 < paid t) :
    ∀ t ∈ Set.Ioc (0 : ℝ) T, D t / r ^ 2 < 1 := by
  intro t ht
  apply (div_lt_iff₀ (sq_pos_of_pos hr)).mpr
  linarith only [law t ht, paidPositive t ht, initial]

end

end AttackOnStokes.Bridges.B14
