import Spine.Bridges.WR05C_L2R
import Spine.Bridges.WR05C_L5_TRACE

/-! # M4.1R · Euclidean Stokes graph and its inverse

Scope. Use Euclidean band solutions, their uniform estimates and the independent trace theorem.

Registered identity. On ℝⁿ, S_ν S_ν⁻¹=I, S_ν⁻¹ S_ν=I, and ‖ev_t S_ν⁻¹‖²=1+νt in the weighted
coordinate metric.

Proof status in the dossier. Derived on the registered inputs. The sources calibrate the
Euclidean symbol. The all-dimensional onto isometry and sharp coordinate trace norm require the
distributional limit and the positive-measure low-frequency test.

Dossier: endpoints/subspines/M4.1R.md
-/

namespace AttackOnStokes.Bridges.M4_1R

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
  evalNormSq : ℝ → ℝ
  horizon : ℝ

variable {A F X : Type*} [TopologicalSpace X] (ctx : Context A F X)

/-- Band convergence produces the unshifted Stokes solution for all inhomogeneous H^s data and
L²H^(s−1) forcing. Inputs: fourier_weak_derivative_distribution. -/
def step1 : Prop :=
  ∀ a f, Filter.Tendsto (fun n => ctx.band n a f) Filter.atTop (nhds (ctx.solve a f))

/-- The Euclidean graph has a two-sided inverse given by the physical Duhamel integral. Inputs: S1,
fourierIntegralInv_heatGaussian. -/
def step2 : Prop :=
  (∀ a f, ctx.coords (ctx.solve a f) = (a, f)) ∧ (∀ u, ctx.solve (ctx.coords u).1 (ctx.coords u).2 =
    u)

/-- At fixed t the squared norm of the trace map on the weighted coordinate sum is 1+νt. Inputs: S2. -/
def step3 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.evalNormSq t = 1 + ctx.nu * t

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_1R
