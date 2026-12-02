import Spine.Bridges.M11_1

/-! # M11.2 · PC_SHARPNESS_LIMIT

Scope. M11.1, monotonic finite-box observables in p and physical interior threshold 0<p_c<1. For
each fixed p₋<p_c assume θ_R(p₋)=o(1/R). For each p₊>p_c assume liminf_R θ_R(p₊)>0.

Registered identity. For any choice of finite roots, p_R→p_c(d,q) under the registered
subcritical, supercritical and monotonicity hypotheses.

Proof status in the dossier. Derived on the registered inputs. The abstract squeeze is available
as ordinary local Lean source. Physical FK sharpness, identification of p_c and bounds for the
chosen wired boxes are supplied externally.

Dossier: endpoints/subspines/M11.2.md
-/

namespace AttackOnStokes.Bridges.M11_2

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  critical : ℝ
  probability : ℕ → ℝ → ℝ

variable (ctx : Context)

def Context.subcritical : Prop :=
  ∀ p ∈ Set.Ioo 0 ctx.critical,
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ctx.probability n p) Filter.atTop (nhds 0)

def Context.supercritical : Prop :=
  ∀ p ∈ Set.Ioo ctx.critical 1, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ ctx.probability n p

def Context.monotone : Prop :=
  ∀ n, MonotoneOn (ctx.probability n) (Set.Icc (0 : ℝ) 1)

/-- Subcritical and supercritical estimates place the target strictly between the two wired
probabilities. Inputs: positive_bound_eventually_above. -/
def step1 : Prop :=
  ctx.subcritical → ctx.supercritical → ∀ a b, 0 < a → a < ctx.critical → ctx.critical < b → b < 1 →
    ∀ᶠ n : ℕ in Filter.atTop, ctx.probability n a < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) <
    ctx.probability n b

/-- Every sequence of finite roots converges to the physical threshold under those hypotheses.
Inputs: S1, crossingRoots_tendsto. -/
def step2 : Prop :=
  ctx.critical ∈ Set.Ioo (0 : ℝ) 1 → ctx.subcritical → ctx.supercritical → ctx.monotone →
    ∀ p : ℕ → ℝ, (∀ n, 1 ≤ n → p n ∈ Set.Ioo (0 : ℝ) 1 ∧
      ctx.probability n (p n) = 1 / ((n : ℝ) + 1)) →
      Filter.Tendsto p Filter.atTop (nhds ctx.critical)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx

end

end AttackOnStokes.Bridges.M11_2
