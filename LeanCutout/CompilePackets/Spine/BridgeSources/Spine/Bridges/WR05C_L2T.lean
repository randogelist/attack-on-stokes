import Spine.Bridges.WR05C_L1

/-! # WR05C-L2T · Periodic Stokes on finite Fourier cutoffs

Scope. Use the unit-period physical eigenvalue, n velocity components, conjugate mode pairs,
transverse initial data and forcing. Distinguish the continuous-time forcing core from L²
forcing.

Registered identity. K(t)+ν⁻¹∫‖u′‖²_(s−1)+ν∫‖Au‖²_(s−1)=G_t−δE_(s−1)(0), K=E_s−δE_(s−1),
δ∈{0,1}, G_t=E_s(0)+ν⁻¹∫₀ᵗ‖f‖²_(s−1).

Proof status in the dossier. Derived on the registered inputs. The indexed ingredients fix the
scalar evolution, derivative and torus normalization. Summing the integrated identity for
arbitrary L² forcing and both metrics gives the stated finite-band linear construction.

Dossier: endpoints/subspines/WR05C-L2T.md
-/

namespace AttackOnStokes.Bridges.WR05C_L2T

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  nu : ℝ
  horizon : ℝ
  budget : ℝ → ℝ
  energy : ℝ → ℝ
  derivativeSq : ℝ → ℝ
  dissipation : ℝ → ℝ
  laplaceSq : ℝ → ℝ
  bandODE : ℕ → X → Prop
  lowerEnergy : ℝ → ℝ
  metricShift : ℝ

variable {X : Type*} (ctx : Context X)

/-- A symmetric finite set of nonzero modes carries an actual periodic Stokes trajectory. Inputs:
unitModes, periodicGalerkinRhs, caloricVolterra_hasDerivAt. -/
def step1 : Prop :=
  ∀ n, ∃ u, ctx.bandODE n u

/-- The finite sum has an exact energy identity in both metrics. Inputs: S1,
hasDerivWithinAt_complex_normSq. -/
def step2 : Prop :=
  (ctx.metricShift = 0 ∨ ctx.metricShift = 1) → ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.energy t -
    ctx.metricShift * ctx.lowerEnergy t + ctx.derivativeSq t / ctx.nu + ctx.nu * ctx.laplaceSq t =
    ctx.budget t - ctx.metricShift * ctx.lowerEnergy 0

/-- The torus gap gives uniform inhomogeneous trace and smoothing bounds. Inputs: S2, unitModes,
periodicGalerkinRhs. -/
def step3 : Prop :=
  ctx.metricShift = 1 → ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.energy t ≤ ctx.budget ctx.horizon ∧
    ctx.nu * ctx.dissipation t ≤ (1 + (4 * Real.pi ^ 2)⁻¹) ^ 2 * ctx.budget ctx.horizon

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.WR05C_L2T
