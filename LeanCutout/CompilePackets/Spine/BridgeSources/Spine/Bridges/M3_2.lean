import Spine.Bridges.M3_1
import Spine.Bridges.M4_4

/-! # M3.2 · GGH_REGULARITY_HORIZON_COMPATIBILITY

Scope. At fixed a,ν obtain actual M3.1 graph hits on a cofinal sequence Tₙ→∞, with native
restriction and uniqueness. Alternatively obtain a prefix and an independently matching smooth
tail in the periodic 3D contract.

Registered identity. u|[0,T_n]=u_n for all n, or, on unit T³, U=u_front before η and U=u_tail
after η, with equality on their overlap.

Proof status in the dossier. Derived on the registered inputs. Either same-datum cofinal
availability or a cutoff-crossing classical front and its same-datum Leray–Hopf path supplies
the appropriate antecedent. The periodic tail theorem alone supplies no arbitrary-datum prefix.

Dossier: endpoints/subspines/M3.2.md
-/

namespace AttackOnStokes.Bridges.M3_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  hit : ℝ → A → X → Prop
  restrict : ℝ → X → X
  globalSolution : A → X → Prop
  matchedPeriodicTail : A → X → X → Prop
  glued : X → X → X

variable {A X : Type*} (ctx : Context A X)

/-- A cofinal same-datum family agrees on every common prefix. Inputs: initial_front_restrict,
initial_classical_front_unique. -/
def step1 : Prop :=
  ∀ a s t u v, 0 < s → s ≤ t → ctx.hit s a u → ctx.hit t a v → ctx.restrict s v = u

/-- Compatible compact prefixes define one global regular solution. Inputs: S1,
maximal_classical_front_exists_of_front. -/
def step2 : Prop :=
  ∀ a (T : ℕ → ℝ) (u : ℕ → X), (∀ n, 0 < T n) → Filter.Tendsto T Filter.atTop Filter.atTop → (∀ n,
    ctx.hit (T n) a (u n)) → ∃ U, ctx.globalSolution a U ∧ ∀ n, ctx.restrict (T n) U = u n

/-- A calibrated prefix and tail yield the same gluing conclusion. Inputs:
maximal_front_tail_gluing_of_leray_hopf. -/
def step3 : Prop :=
  ∀ a u v, ctx.matchedPeriodicTail a u v → ctx.globalSolution a (ctx.glued u v)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M3_2
