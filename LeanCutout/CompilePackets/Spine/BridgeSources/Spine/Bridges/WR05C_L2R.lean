import Spine.Bridges.WR05C_L1

/-! # WR05C-L2R · Euclidean Stokes on bounded frequency bands

Scope. Use Lebesgue frequencies and m=1+4π²|ξ|², real solenoidal data and L²-time forcing. Each
retained band is an infinite-dimensional Hilbert space.

Registered identity. E_s(t)≤(1+νt)G_t and ν⁻¹∫₀ᵀ‖u′‖²_(s−1)+ν∫₀ᵀ‖u‖²_(s+1)≤(1+νT)²G_T,
G_t=E_s(0)+ν⁻¹∫₀ᵗ‖f‖²_(s−1).

Proof status in the dossier. Derived on the registered inputs. The Gaussian and Volterra sources
do not construct an infinite-rank band ODE. Bochner differentiation and the unshifted estimates
provide that part of the Euclidean derivation without a spectral gap.

Dossier: endpoints/subspines/WR05C-L2R.md
-/

namespace AttackOnStokes.Bridges.WR05C_L2R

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

variable {X : Type*} (ctx : Context X)

/-- The Euclidean bounded-band problem is a Bochner ODE even though the band has infinite rank.
Inputs: fourierIntegralInv_heatGaussian, caloricVolterra_hasDerivAt. -/
def step1 : Prop :=
  ∀ n, ∃ u, ctx.bandODE n u

/-- The forcing square controls the unshifted derivative and the high-frequency dissipation. Inputs:
S1. -/
def step2 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.derivativeSq t / ctx.nu + ctx.nu * ctx.laplaceSq t ≤
    ctx.budget t

/-- An independent primitive estimate supplies the low frequencies with no inverse Laplacian.
Inputs: S2. -/
def step3 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.energy t ≤ (1 + ctx.nu * t) * ctx.budget t ∧
    ctx.derivativeSq t / ctx.nu + ctx.nu * ctx.dissipation t ≤ (1 + ctx.nu * t) ^ 2 * ctx.budget t

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.WR05C_L2R
