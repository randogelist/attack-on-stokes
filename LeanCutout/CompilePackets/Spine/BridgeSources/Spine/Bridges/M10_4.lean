import Spine.Bridges.M10_3

/-! # M10.4 · FORCED_TERMINAL_TRACE_ONE

Scope. M10.3. H is separable, u is strongly measurable, e=u/‖u‖ on u≠0 and P_u=e⊗e* there, with
ρ=P_u=0 on {u=0}.

Registered identity. Tr Πₛ([s,t])=1−exp(−∫ₛᵗρ), and Tr Πₛ([s,T))=1 ⇔ ∫ₛᵀρ=∞.

Proof status in the dossier. Derived on the registered inputs. Parseval and a coordinate
projection give local input. The variable projection, trace-class integral and terminal passage
are paper steps. Linking a singular trajectory to infinite action uses M10.2.

Dossier: endpoints/subspines/M10.4.md
-/

namespace AttackOnStokes.Bridges.M10_4

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] where
  projector : ℝ → H
  rate : ℝ → ℝ
  positive : H → Prop
  trace : H →L[ℝ] ℝ
  start : ℝ
  terminal : ℝ

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] (ctx : Context H)

def Context.action (t : ℝ) : ℝ := ∫ r in ctx.start..t, ctx.rate r

def Context.terminalAction : ℝ≥0∞ :=
  ∫⁻ r in Set.Ico ctx.start ctx.terminal, ENNReal.ofReal (ctx.rate r)

def Context.density (t : ℝ) : H := (Real.exp (-ctx.action t) * ctx.rate t) • ctx.projector t

/-- The restarted measure is supported on the specified half-open interval. -/
def Context.operatorMass (B : Set ℝ) : H :=
  ∫ t in B ∩ Set.Ico ctx.start ctx.terminal, ctx.density t

/-- The rank-one density is strongly measurable and has integrable trace norm. Inputs:
torusSobolevRankOne_repr. -/
def step1 : Prop :=
  (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ico ctx.start ctx.terminal),
    0 ≤ ctx.rate t ∧ ctx.positive (ctx.projector t) ∧
      (ctx.rate t ≠ 0 → ctx.trace (ctx.projector t) = 1)) ∧
  MeasureTheory.StronglyMeasurable (fun t : Set.Ico ctx.start ctx.terminal => ctx.density t.val) ∧
  MeasureTheory.IntegrableOn ctx.density (Set.Ico ctx.start ctx.terminal)

/-- Its integral is a positive, countably additive measure in trace norm. Inputs: S1, basis_energy. -/
def step2 : Prop :=
  (∀ B : Set ℝ, MeasurableSet B → ctx.positive (ctx.operatorMass B)) ∧ ∀ B : ℕ → Set ℝ, (∀ n,
    MeasurableSet (B n)) → Pairwise (fun i j => Disjoint (B i) (B j)) → HasSum (fun n =>
    ctx.operatorMass (B n)) (ctx.operatorMass (⋃ n, B n))

/-- Terminal trace reaches one precisely at infinite intrinsic action. Inputs: S2. -/
def step3 : Prop :=
  (∀ t ∈ Set.Ico ctx.start ctx.terminal, ctx.trace (ctx.operatorMass (Set.Icc ctx.start t)) = 1 -
    Real.exp (-ctx.action t)) ∧ (ctx.trace (ctx.operatorMass (Set.Ico ctx.start ctx.terminal)) = 1 ↔
    ctx.terminalAction = ⊤)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M10_4
