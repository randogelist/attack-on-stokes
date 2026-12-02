import Spine.Bridges.WR05C_L2T
import Spine.Bridges.WR05C_L5_TRACE

/-! # M4.1T · Periodic Stokes graph and its inverse

Scope. Use the common trace, the finite periodic construction and the Hilbert sum with forcing
weight ν⁻¹.

Registered identity. S_ν⁻¹(a,f)(t)=e^(−νtA)a+∫₀ᵗe^(−ν(t−q)A)f(q)dq on mean-zero Tⁿ, with
‖S_ν⁻¹(a,f)‖²_G=‖a‖²_s+ν⁻¹‖f‖²_(L²H^(s−1)).

Proof status in the dossier. Derived on the registered inputs. The graph completeness and
inverse on Tⁿ hold in the selected pullback metric under the domain derivation. Applying the 3D
source constants still requires matching homogeneous frequency weights and zero-mode
conventions.

Dossier: endpoints/subspines/M4.1T.md
-/

namespace AttackOnStokes.Bridges.M4_1T

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  nu : ℝ
  coords : X → A × F
  solve : A → F → X
  graphSq : X → ℝ
  dataSq : A → ℝ
  forceSq : F → ℝ
  band : ℕ → A → F → X
  traceBudget : X → ℝ
  smoothingBudget : X → ℝ
  budgetConstant : ℝ
  evalAt : ℝ → X → A
  heatAt : ℝ → A → A
  retardedForce : ℝ → F → A
  horizon : ℝ

variable {A F X : Type*} [TopologicalSpace X] [Add A] (ctx : Context A F X)

/-- Finite-band approximants converge simultaneously in the three native norms. Inputs:
criticalSobolevCutoff_tendsto, CRITICAL_HHALF_STRONG_TRACE. -/
def step1 : Prop :=
  ∀ a f, Filter.Tendsto (fun n => ctx.band n a f) Filter.atTop (nhds (ctx.solve a f))

/-- Every coordinate pair is realized, and zero coordinates have zero kernel. Inputs: S1,
periodicGalerkinRhs. -/
def step2 : Prop :=
  ((∀ a f, ctx.coords (ctx.solve a f) = (a, f)) ∧ (∀ u, ctx.solve (ctx.coords u).1 (ctx.coords u).2
    = u)) ∧ ∀ a f t, t ∈ Set.Icc (0 : ℝ) ctx.horizon → ctx.evalAt t (ctx.solve a f) = ctx.heatAt t a
    + ctx.retardedForce t f

/-- The two periodic graph metrics have the stated isometry and separate trace budgets. Inputs: S2,
criticalSobolevRepr. -/
def step3 : Prop :=
  (∀ a f, ctx.graphSq (ctx.solve a f) = ctx.dataSq a + ctx.forceSq f / ctx.nu) ∧ ∀ a f,
    ctx.traceBudget (ctx.solve a f) + ctx.smoothingBudget (ctx.solve a f) ≤ ctx.budgetConstant *
    (ctx.dataSq a + ctx.forceSq f / ctx.nu)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ((∀ a f, ctx.coords (ctx.solve a f) = (a, f)) ∧ (∀ u, ctx.solve (ctx.coords u).1 (ctx.coords u).2
    = u)) ∧ (∀ a f, ctx.graphSq (ctx.solve a f) = ctx.dataSq a + ctx.forceSq f / ctx.nu) ∧ ∀ a f t,
    t ∈ Set.Icc (0 : ℝ) ctx.horizon → ctx.evalAt t (ctx.solve a f) = ctx.heatAt t a +
    ctx.retardedForce t f

end

end AttackOnStokes.Bridges.M4_1T
