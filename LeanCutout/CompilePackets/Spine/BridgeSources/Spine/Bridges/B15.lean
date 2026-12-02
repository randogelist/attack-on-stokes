import Spine.Bridges.Prelude
import Spine.M07.ConditionalPackage
import Spine.Bridges.M3_1

/-! # B15 · Critical-to-safe graph

Implementation brief: Spine/bridges/B15.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B15

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

def conclusion {A C S Y V P : Type*} (smooth : A → Prop) (criticalHit : A → C → Prop)
    (graph : S → Y) (target : A → Y) (criticalVelocity : C → ℝ → V)
    (safeVelocity : S → ℝ → V) (trace : S → A) (pressure : S → ℝ → P)
    (normalized : (ℝ → P) → Prop) (T : ℝ) : Prop :=
  ∀ a u, smooth a → criticalHit a u →
    ∃ v, graph v = target a ∧ Set.EqOn (safeVelocity v) (criticalVelocity u) (Set.Icc 0 T) ∧
      trace v = a ∧ normalized (pressure v)

/-- Safe-graph uniqueness identifies any two lifts of this precise critical hit. -/
theorem uniqueLift {A C S Y V P : Type*} (smooth : A → Prop) (criticalHit : A → C → Prop)
    (graph : S → Y) (target : A → Y) (criticalVelocity : C → ℝ → V)
    (safeVelocity : S → ℝ → V) (trace : S → A) (pressure : S → ℝ → P)
    (normalized : (ℝ → P) → Prop) (T : ℝ)
    (lift : conclusion smooth criticalHit graph target criticalVelocity safeVelocity trace
      pressure normalized T)
    (unique : ∀ a v w, graph v = target a → graph w = target a → v = w)
    {a : A} {u : C} (ha : smooth a) (hu : criticalHit a u) :
    ∃! v, graph v = target a ∧ Set.EqOn (safeVelocity v) (criticalVelocity u) (Set.Icc 0 T) ∧
      trace v = a ∧ normalized (pressure v) := by
  obtain ⟨v, hv⟩ := lift a u ha hu
  exact ⟨v, hv, fun w hw => unique a w v hw.1 hv.1⟩

end

end AttackOnStokes.Bridges.B15
