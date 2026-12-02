import Spine.Bridges.Prelude

/-! # M11.1 · PC_FINITE_FK_UNIT_ROOT

Scope. On a finite wired FK box of radius R≥1 the edge-probability observable θ_R=C_R/Z_R is
continuous on [0,1], with endpoints 0,1 and positive partition Z_R. For uniqueness add strict
increase.

Registered identity. (R+1) C_R(p_R,q)=Z_R(p_R,q) for some 0<p_R<1, d≥2, R≥1, q≥1.

Proof status in the dossier. Derived on the registered inputs. The finite box and general
crossing theorem are local. Wiring, the random-cluster edge subsets, connectivity sums and their
endpoints are exhibited on paper. A spin/FK identification is only needed to reuse spin-specific
observables.

Dossier: endpoints/subspines/M11.1.md
-/

namespace AttackOnStokes.Bridges.M11_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  dimension : ℕ
  radius : ℕ
  clusterWeight : ℝ
  connection : ℝ → ℝ
  partition : ℝ → ℝ

variable (ctx : Context)

/-- The finite wired connectivity probability is a continuous ratio even at p=0,1. Inputs: boxEdges. -/
def step1 : Prop :=
  ContinuousOn (fun p => ctx.connection p / ctx.partition p) (Set.Icc (0 : ℝ) 1) ∧ ∀ p ∈ Set.Icc (0
    : ℝ) 1, 0 < ctx.partition p

/-- The finite wired root satisfies an exact partition-sum identity. Inputs: S1, finiteRoot_exists. -/
def step2 : Prop :=
  2 ≤ ctx.dimension → 1 ≤ ctx.radius → 1 ≤ ctx.clusterWeight → ∃ p ∈ Set.Ioo (0 : ℝ) 1, ((ctx.radius
    : ℝ) + 1) * ctx.connection p = ctx.partition p

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

end

end AttackOnStokes.Bridges.M11_1
