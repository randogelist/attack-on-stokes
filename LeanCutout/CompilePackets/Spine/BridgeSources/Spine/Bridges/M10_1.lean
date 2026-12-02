import Spine.Bridges.M4_2

/-! # M10.1 · FORCED_CRITICAL_DIRECTIONAL_ENERGY

Scope. On a smooth forced trajectory fix the homogeneous critical pivot H=Ḣˢ, V=Ḣˢ⁺¹, V′=Ḣˢ⁻¹,
s=d/2−1, ν>0. Calibrate ⟨Au,u⟩=‖u‖²_V, the nonlinear pairing and pressure removal.

Registered identity. 2Y′+2νZ−4Re⟨f,u⟩=λY and Y′+νZ/2≤ρY/2+2‖f‖²_{V′}/ν.

Proof status in the dossier. Derived on the registered inputs. The energy and Young calculation
closes once the physical continuum pivot and its chain rule are supplied. The cited Galerkin and
Leray declarations cover periodic three-dimensional modes.

Dossier: endpoints/subspines/M10.1.md
-/

namespace AttackOnStokes.Bridges.M10_1

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context where
  nu : ℝ
  slab : Set ℝ
  energy : ℝ → ℝ
  energyDt : ℝ → ℝ
  diss : ℝ → ℝ
  transport : ℝ → ℝ
  pairing : ℝ → ℝ
  forceNorm : ℝ → ℝ
  rate : ℝ → ℝ
  positiveRate : ℝ → ℝ

variable (ctx : Context)

/-- The homogeneous pivot gives the directional energy on a physical trajectory. Inputs:
GalerkinSolution.criticalEnergy_balance, pressureFromTransport_recovery. -/
def step1 : Prop :=
  ∀ t ∈ ctx.slab, ctx.energyDt t / 2 = -ctx.nu * ctx.diss t - ctx.transport t + ctx.pairing t

/-- The directional rate removes exactly two copies of the nonlinear term. Inputs: S1,
complex_normSq_hasDerivAt. -/
def step2 : Prop :=
  ∀ t ∈ ctx.slab, ctx.rate t * ctx.energy t = -2 * ctx.nu * ctx.diss t - 4 * ctx.transport t

/-- The positive rate controls the forced energy inequality. Inputs: S2, critical_young_square. -/
def step3 : Prop :=
  ∀ t ∈ ctx.slab, ctx.energyDt t + ctx.nu * ctx.diss t / 2 ≤ ctx.positiveRate t * ctx.energy t / 2 +
    2 * ctx.forceNorm t ^ 2 / ctx.nu

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  ∀ t ∈ ctx.slab, 2 * ctx.energyDt t + 2 * ctx.nu * ctx.diss t - 4 * ctx.pairing t = ctx.rate t *
    ctx.energy t ∧ ctx.energyDt t + ctx.nu * ctx.diss t / 2 ≤ ctx.positiveRate t * ctx.energy t / 2
    + 2 * ctx.forceNorm t ^ 2 / ctx.nu

end

end AttackOnStokes.Bridges.M10_1
