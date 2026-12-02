import Spine.Bridges.M9_4R

/-! # M9.8 · FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT

Scope. For a pure Euclidean lift in n=3+m, m>0, take a finite-energy R³ seed (u,p,f) and a
smooth compact transverse cutoff χ(y) equal to one on a ball. The seed force has the required
support and smoothness. The lifted force must meet the same requirements through T*.

Registered identity. F_horizontal=χf+(χ²−χ)B(u,u)−ν(Δᵧχ)u and F_vertical=p∇ᵧχ.

Proof status in the dossier. Open beyond the deductions below. TFRLₙ remains open for pure ℝⁿ,
n>3. The displayed force is smooth preterminally; no linked local declaration cancels its
terminal collar terms, constructs an admissible lift or proves the target competitor exclusion.

Dossier: endpoints/subspines/M9.8.md
-/

namespace AttackOnStokes.Bridges.M9_8

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (Y X V C : Type*) where
  nu : ℝ
  pressure : ℝ
  baseEnergy : ℝ
  cutoffSq : ℝ
  localizedEnergy : ℝ
  constantEnergy : ℝ≥0∞
  chi : Y → ℝ
  lapChi : Y → ℝ
  baseForce : X
  nonlinear : X
  velocity : X
  horizontal : Y → X
  vertical : Y → V
  gradChi : Y → V
  corePreserved : Prop
  admissibleCorrection : C → Prop
  cancelsCollar : C → Prop
  smoothTerminalForce : C → Prop
  preservesSingularCore : C → Prop
  excludesTargetCompetitors : C → Prop

variable {Y X V C : Type*} [AddCommGroup X] [Module ℝ X] [SMul ℝ V] (ctx : Context Y X V C)

/-- A nonzero constant suspension of the R³ seed to pure ℝ^(3+m), m>0, fails the energy condition.
Inputs: CandidateProperties, CompactLocalBlowup. -/
def step1 : Prop :=
  0 < ctx.baseEnergy → ctx.constantEnergy = ⊤

/-- Transverse localization repairs the energy and preserves the singular core. -/
def step2 : Prop :=
  ctx.localizedEnergy = ctx.cutoffSq * ctx.baseEnergy ∧ ctx.corePreserved

/-- The localized pressure-form residual identifies the unresolved terms exactly. Inputs: S2,
navierStokesResidual. -/
def step3 : Prop :=
  ∀ y, ctx.horizontal y = ctx.chi y • ctx.baseForce + (ctx.chi y ^ 2 - ctx.chi y) • ctx.nonlinear -
    (ctx.nu * ctx.lapChi y) • ctx.velocity ∧ ctx.vertical y = ctx.pressure • ctx.gradChi y

/-- A sufficient repair has an explicit remaining requirement. Inputs: S3. -/
def step4 : Prop :=
  ∀ h, ctx.admissibleCorrection h → ctx.cancelsCollar h → ctx.smoothTerminalForce h

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  ∃ h, ctx.admissibleCorrection h ∧ ctx.cancelsCollar h ∧ ctx.smoothTerminalForce h ∧
    ctx.preservesSingularCore h ∧ ctx.excludesTargetCompetitors h

end

end AttackOnStokes.Bridges.M9_8
