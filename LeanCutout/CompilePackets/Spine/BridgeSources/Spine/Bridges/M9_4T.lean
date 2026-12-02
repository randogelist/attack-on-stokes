import Spine.Bridges.Prelude

/-! # M9.4T · FDSN_PERIODIC_THREE_DIMENSIONAL_SEED_ADAPTER

Scope. Use the accepted periodic_corollary at upstream f9e8bc5, including its
compressed-candidate periodization when the support gap at time zero is needed. Match the
receiving FDSN.Seed contract at fb78468. Both source declarations are specific to three physical
dimensions.

Registered identity. For ν>0 the selected periodic witness yields FDSN.Seed(ν,1,u,p,f), u(0)=0,
and excludes GlobalSmoothSolution(ν,f) for that same f.

Proof status in the dossier. Derived on the registered inputs. Paper adapter uses the specific
compressed construction for the positive support gap. Transporting its actual derivatives,
measures and predicates from Lean 4.34.0-rc2 to the receiving 4.33.0 foundation still needs
verification.

Dossier: endpoints/subspines/M9.4T.md
-/

namespace AttackOnStokes.Bridges.M9_4T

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
  positiveForceGap : W → Prop
  globalPeriodicSmoothCompetitor : ℝ → W → Prop

variable {W : Type*} (ctx : Context W)

/-- Select the periodic witness with a genuine positive gap in its forcing. Inputs:
periodic_corollary, force_support, of_compact_candidate, periodize_eq_zero_of_timeSlice. -/
def step1 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.positiveForceGap w

/-- The receiving seed has the required equation and trace at time zero. Inputs: S1,
theorem_1_1_with_initial_rest, compressedCandidate, periodize_eq_zero_of_timeSlice,
timeDerivative. -/
def step2 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.seed nu w ∧ ctx.fromRest w

/-- The periodic energy fields are finite through the singular endpoint. Inputs: S2,
cubeIntegral_transport_energy_zero, cubeIntegral_pressure_energy_zero,
cubeIntegral_laplacian_energy, Seed. -/
def step3 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.finiteEnergy w ∧ ctx.finiteDissipation w ∧ ctx.fromRest w

/-- The selected witness retains cofinal speed growth and the periodic competitor exclusion. Inputs:
S1, exists_cube_representative, CandidateProperties.no_global_solution. -/
def step4 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.seed nu w ∧ ctx.fromRest w ∧ ctx.finiteEnergy w ∧
    ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧ ctx.positiveForceGap w ∧ ¬
    ctx.globalPeriodicSmoothCompetitor nu w

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step4 ctx

end

end AttackOnStokes.Bridges.M9_4T
