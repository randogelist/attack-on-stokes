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

end

end AttackOnStokes.Bridges.B15
