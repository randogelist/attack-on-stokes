import Spine.Bridges.M9_1
import Spine.Bridges.M9_4T
import Spine.Bridges.FDSN_PRODUCT

/-! # M9.5 · FDSN_PERIODIC_ALL_DIMENSIONAL_SUSPENSION

Scope. Take a matched periodic 3D seed and n≥3. Give the transverse unit torus its Haar volume V
and the product its native pressure-form operators.

Registered identity. For n≥3 the lifted Tⁿ solution with its prescribed force and zero trace has
no global smooth periodic competitor.

Proof status in the dossier. Derived on the registered inputs. The target-dimensional
compact-torus uniqueness estimate is a mathematical derivation. The copied 3D uniqueness theorem
cannot be directly instantiated at n>3.

Dossier: endpoints/subspines/M9.5.md
-/

namespace AttackOnStokes.Bridges.M9_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (B L : Type*) where
  seed : B → Prop
  lift : ℕ → B → L
  preterminal : ℕ → L → Prop
  fromRest : ℕ → L → Prop
  competitor : ℕ → L → L → Prop
  agreesOn : ℝ → L → L → Prop

variable {B L : Type*} (ctx : Context B L)

/-- A three-dimensional periodic seed lifts to a preterminal Tⁿ solution for each n≥3. Inputs:
periodic_corollary, Seed, unitProductMeasure_probability. -/
def step1 : Prop :=
  ∀ n, 3 ≤ n → ∀ b, ctx.seed b → ctx.preterminal n (ctx.lift n b) ∧ ctx.fromRest n (ctx.lift n b)

/-- Classical uniqueness on the target torus follows on every slab [0,b], b<1. Inputs: S1,
classical_uniqueness_on_Icc, gronwall_zero. -/
def step2 : Prop :=
  ∀ n, 3 ≤ n → ∀ b v, ctx.seed b → ctx.competitor n (ctx.lift n b) v → ∀ t ∈ Set.Ico (0 : ℝ) 1,
    ctx.agreesOn t v (ctx.lift n b)

/-- There is no global smooth periodic competitor for this lifted force and initial trace. Inputs:
S2. -/
def step3 : Prop :=
  ∀ n, 3 ≤ n → ∀ b, ctx.seed b → ¬ ∃ v, ctx.competitor n (ctx.lift n b) v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M9_5
