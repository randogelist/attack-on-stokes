import Spine.Bridges.M4_2
import Spine.Bridges.M3_1

/-! # D4-CRITICAL · CRITICAL_SMALL_DIMENSIONAL_EXTENSION

Scope. Work in inhomogeneous H^s for finite-energy data, with homogeneous physical derivative
norms in the absorption estimate. Set the mean to zero on T^d and retain the independent L²
control at Euclidean low frequency. Establish a dimension/domain-specific calibrated homogeneous
convection bound; the source estimate at s=1/2 is a three-dimensional anchor.

Registered identity. s=d/2−1, α=(d−1)/2, μ=‖a‖Ḣˢ, δ=ν−D_{d,Ω}μ>0 ⇒ ∫₀∞‖u(t)‖⁴Ḣᵅdt≤μ⁴/(2δ), with
D_{2,Ω}=0 for the energy pairing.

Proof status in the dossier. Derived on the registered inputs. The five-step global small-data
implication follows on paper with M4.1/M4.2/M3.1. The ordinary local energy theorems are scoped
examples, not all-dimensional critical well-posedness declarations. The D_{d,Ω} formula does not
change the original CH01 constant. An exact strict chart still needs the representation adapter.

Dossier: endpoints/subspines/D4-CRITICAL.md
-/

namespace AttackOnStokes.Bridges.D4_CRITICAL

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (A X : Type*) where
  dim : ℕ
  nu : ℝ
  diagonal : ℝ
  size : A → ℝ
  admissible : A → Prop
  criticalPath : A → X → Prop
  maximal : A → X → Prop
  globalPath : A → X → Prop
  energyBudget : ℝ → X → Prop
  contCriterion : ℝ → X → Prop
  quartic : X → ℝ
  diagonalPairing : A → ℝ
  dissipation : A → ℝ
  withinLifetime : X → ℝ → Prop
  kinetic : ℝ → X → ℝ
  criticalSq : ℝ → X → ℝ
  enstrophyIntegral : ℝ → X → ℝ
  highIntegral : ℝ → X → ℝ
  initialKinetic : A → ℝ

variable {A X : Type*} (ctx : Context A X)

/-- A calibrated homogeneous diagonal constant exists in each physical domain. Inputs:
FINITE_CRITICAL_NONLINEAR_BOUND, projectedTransport_energy_zero. -/
def step1 : Prop :=
  (∀ a, |ctx.diagonalPairing a| ≤ ctx.diagonal * ctx.size a * ctx.dissipation a) ∧ (ctx.dim = 2 →
    ctx.diagonal = 0)

/-- Every finite-energy solenoidal datum in the stated class starts a unique local physical critical
graph trajectory. -/
def step2 : Prop :=
  ∀ a, ctx.admissible a → ∃! u, ctx.maximal a u ∧ ctx.criticalPath a u

/-- The rough-data solution obeys both energy budgets throughout its maximal interval. Inputs: S1,
S2, CRITICAL_DISSIPATION_BUDGET, GalerkinSolution.criticalEnergy_balance,
criticalGalerkin_dissipation_budget, projectedTransport_energy_zero. -/
def step3 : Prop :=
  ∀ a u, ctx.maximal a u → ctx.diagonal * ctx.size a < ctx.nu → ∀ T : ℝ, 0 < T → ctx.withinLifetime
    u T → ctx.energyBudget T u ∧ ctx.kinetic T u + 2 * ctx.nu * ctx.enstrophyIntegral T u =
    ctx.initialKinetic a ∧ ctx.criticalSq T u + 2 * (ctx.nu - ctx.diagonal * ctx.size a) *
    ctx.highIntegral T u ≤ ctx.size a ^ 2

/-- The homogeneous bound controls the inhomogeneous continuation criterion on every finite
interval. Inputs: S3, finite_weighted_fourier_interpolation, weighted_action_le_initial_energy. -/
def step4 : Prop :=
  ∀ u T, 0 < T → ctx.energyBudget T u → ctx.contCriterion T u

/-- A finite maximal lifetime is impossible and the same solution realizes the physical conclusion.
Inputs: S4. -/
def step5 : Prop :=
  ∀ a, ctx.admissible a → ctx.diagonal * ctx.size a < ctx.nu →
    ∃ u, ctx.maximal a u ∧ ctx.criticalPath a u ∧ ctx.globalPath a u ∧
      (∀ T : ℝ, 0 < T → ctx.withinLifetime u T) ∧
      ctx.quartic u ≤ ctx.size a ^ 4 / (2 * (ctx.nu - ctx.diagonal * ctx.size a))

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step2 ctx ∧ step3 ctx ∧ step5 ctx

end

end AttackOnStokes.Bridges.D4_CRITICAL
