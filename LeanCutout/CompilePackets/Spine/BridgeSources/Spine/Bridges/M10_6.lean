import Spine.Bridges.M4_1
import Spine.Bridges.M4_2
import Spine.Bridges.M10_1

/-! # M10.6 · FORCED_CLOSED_CRITICAL_ADMISSION_BUDGET

Scope. An actual forced Stokes reference U and modified correction w exist on [0,T]. Use cutoff
θ=1 on [0,r²], r>0, κ=ν−K supₓ√x θ(x)>0 for x≥0, the native trilinear bounds and integrable
budget terms.

Registered identity. D(t)+κ∫₀ᵗe^{Θ(r)}‖w(r)‖²_Vdr≤D(0). Thus D(0)/r²≤1 gives θ(‖w‖²_H)=1
throughout the interval of existence.

Proof status in the dossier. Derived on the registered inputs. The finite-horizon readout uses
an actual modified solution, the stated trilinear constants and absolute continuity.
Prolongation and infinite-horizon integrability are extra conditions. This unit bound gives no
formula for Tr Πₛ.

Dossier: endpoints/subspines/M10.6.md
-/

namespace AttackOnStokes.Bridges.M10_6

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X : Type*) where
  kappa : ℝ
  radius : ℝ
  horizon : ℝ
  budget : ℝ → ℝ
  exponent : ℝ → ℝ
  dissipation : ℝ → ℝ
  normSq : ℝ → ℝ
  cutoff : ℝ → ℝ
  exactAt : ℝ → Prop
  matchedExtension : X → Prop
  extendsSolution : X → Prop
  weightedEnergyDt : ℝ → ℝ
  paidMixedTerms : ℝ → ℝ
  paidForce : ℝ → ℝ

variable {X : Type*} (ctx : Context X)

/-- The cutoff makes the quadratic correction dissipative after payment for the mixed terms. Inputs:
critical_young_square. -/
def step1 : Prop :=
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) ctx.horizon), ctx.weightedEnergyDt t +
    ctx.kappa * ctx.dissipation t ≤ ctx.paidMixedTerms t + ctx.paidForce t

/-- The backward tail in D cancels both positive contributions. Inputs: S1,
caloric_primitive_hasDerivAt, primitive_monotone_on_halfopen. -/
def step2 : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.budget t + ctx.kappa * (∫ r in (0 : ℝ)..t, Real.exp
    (ctx.exponent r) * ctx.dissipation r) ≤ ctx.budget 0

/-- The closed budget, including equality, gives an exact forced solution. Inputs: S2. -/
def step3 : Prop :=
  0 < ctx.radius → ctx.budget 0 / ctx.radius ^ 2 ≤ 1 → ∀ t ∈ Set.Icc (0 : ℝ) ctx.horizon, ctx.cutoff
    (ctx.normSq t) = 1 ∧ ctx.exactAt t

/-- Prolongation through a finite endpoint uses the same solution and its endpoint trace. Inputs:
S2, CRITICAL_HHALF_STRONG_TRACE_OF_INTEGRAL_EVOLUTION. -/
def step4 : Prop :=
  ∀ v, ctx.matchedExtension v → ctx.extendsSolution v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

end

end AttackOnStokes.Bridges.M10_6
