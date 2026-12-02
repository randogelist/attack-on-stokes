import Spine.Bridges.Prelude

/-! # M9.4R · FDSN_WHOLE_SPACE_THREE_DIMENSIONAL_SEED_ADAPTER

Scope. Use the accepted theorem_1_1_with_dissipation at upstream f9e8bc5. Its
CandidateProperties, energy inequality, integrated dissipation and exclusion of
GlobalFiniteEnergySolution concern the same fields and force. Match Methboke’s FDSNR3.Seed at
fb78468.

Registered identity. For ν>0 the same selected R³ fields yield FDSNR3.Seed(ν,1,u,p,f) and
¬Nonempty(GlobalFiniteEnergySolution(ν,f)).

Proof status in the dossier. Derived on the registered inputs. The whole-space source does not
exclude arbitrary infinite-energy competitors. Matching spatial operators, within-time
derivatives and physical integrals between foundations remains a consumer obligation.

Dossier: endpoints/subspines/M9.4R.md
-/

namespace AttackOnStokes.Bridges.M9_4R

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (W : Type*) where
  source : ℝ → W → Prop
  seed : ℝ → W → Prop
  fromRest : W → Prop
  finiteEnergy : W → Prop
  finiteDissipation : W → Prop
  coreGrowth : W → Prop
  schwartzOnCompactSlabs : W → Prop
  globalUniformlyFiniteEnergyCompetitor : ℝ → W → Prop

variable {W : Type*} (ctx : Context W)

/-- Choose one R³ witness carrying rest, dissipation and competitor exclusion together. Inputs:
theorem_1_1_with_initial_rest, candidate_energy_estimates. -/
def step1 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.fromRest w ∧ ctx.finiteDissipation w ∧ ¬
    ctx.globalUniformlyFiniteEnergyCompetitor nu w

/-- Compact support gives the required Schwartz bounds on each compact preterminal slab. Inputs: S1,
CandidateProperties, localSchwartz_of_compact_spatialCarrier. -/
def step2 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.schwartzOnCompactSlabs w

/-- The physical seed carries an actual energy bound, dissipation and fixed-core blowup. Inputs: S1,
candidate_energy_estimates, CandidateProperties, CompactLocalBlowup, Seed. -/
def step3 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.finiteEnergy w ∧ ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧
    ctx.seed nu w

/-- The whole-space exclusion has a fixed competitor class. Inputs: S1, GlobalFiniteEnergySolution,
theorem_1_1_with_initial_rest. -/
def step4 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.seed nu w ∧ ctx.fromRest w ∧ ctx.finiteEnergy w ∧
    ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧ ctx.schwartzOnCompactSlabs w ∧ ¬
    ctx.globalUniformlyFiniteEnergyCompetitor nu w

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step4 ctx

end

end AttackOnStokes.Bridges.M9_4R
