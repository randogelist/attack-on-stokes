import Spine.Bridges.M4_1R

/-! # M4.5R · Euclidean smooth data and trajectory density

Scope. Fix the Euclidean Stokes graph and both its data and forcing coordinates. Retain the
inhomogeneous low block and Lebesgue shell bounds.

Registered identity. On ℝⁿ, ‖S⁻¹(a_j,f_j)−S⁻¹(a,f)‖²_G=‖a_j−a‖²_s+ν⁻¹‖f_j−f‖²→0; a_j=a is
permitted for a∈H∞.

Proof status in the dossier. Derived on the registered inputs. Annular smooth approximation and
physical heat reconstruction yield density in the Euclidean Stokes graph and its fibers over H∞.
The real L² density source alone does not impose the weighted transverse condition or time
smoothness.

Dossier: endpoints/subspines/M4.5R.md
-/

namespace AttackOnStokes.Bridges.M4_5R

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A F X : Type*) where
  smoothData : Set A
  smoothForce : Set F
  smoothPath : Set X
  trace : X → A
  solve : A → F → X
  nu : ℝ

variable {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X] (ctx : Context A F X)

/-- Real transverse annular smooth Fourier data are dense in the physical Euclidean coordinates.
Inputs: real_schwartz_dense_at_real, dense_hasCompactSupport,
exists_fourier_complexify_iff_hermitian_eq. -/
def step1 : Prop :=
  Dense ctx.smoothData ∧ Dense ctx.smoothForce

/-- Smooth forcing approximations lift to smooth physical Stokes paths. Inputs:
fourierIntegralInv_heatGaussian, integrable_pow_mul_norm_rieszMultiplier. -/
def step2 : Prop :=
  ∀ (a : ℕ → A) (f : ℕ → F) b g, Filter.Tendsto a Filter.atTop (nhds b) → Filter.Tendsto f
    Filter.atTop (nhds g) → (∀ n, ‖ctx.solve (a n) (f n) - ctx.solve b g‖ ^ 2 = ‖a n - b‖ ^ 2 + ‖f n
    - g‖ ^ 2 / ctx.nu) ∧ Filter.Tendsto (fun n => ctx.solve (a n) (f n)) Filter.atTop (nhds
    (ctx.solve b g))

/-- The exact trace can be maintained for every a in the registered Euclidean smooth core H∞.
Inputs: S1, S2. -/
def step3 : Prop :=
  ∀ a ∈ ctx.smoothData, closure {u | u ∈ ctx.smoothPath ∧ ctx.trace u = a} = {u | ctx.trace u = a}

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M4_5R
