import Spine.Bridges.M9_1
import Spine.Bridges.M9_4R
import Spine.Bridges.FDSN_PRODUCT

/-! # M9.6 · FDSN_R3_CYLINDRICAL_TRANSFER

Scope. Take the R³ seed with its finite-energy competitor class and transverse compact torus of
volume 0<V<∞. Require sufficient product-domain regularity and decay for any comparison.

Registered identity. On ℝ³×Tᵐ: E_U=VE_u, D_U=VD_u. A justified relative-energy comparison
implies absence of a global competitor in that comparison class.

Proof status in the dossier. Conditional on an additional hypothesis. Cylindrical lifting is
derived. A cylinder-wide uniqueness or cutoff argument for every smooth uniformly finite-energy
competitor remains open in this derivation. No corresponding pure Euclidean finite-energy
extension follows.

Dossier: endpoints/subspines/M9.6.md
-/

namespace AttackOnStokes.Bridges.M9_6

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (B L : Type*) where
  volumeFactor : ℝ
  lift : B → L
  energy : ℝ → B → ℝ
  dissipation : ℝ → B → ℝ
  liftEnergy : ℝ → L → ℝ
  liftDissipation : ℝ → L → ℝ
  euclideanSeed : B → Prop
  globalCompetitor : L → L → Prop
  relativeEnergyComparison : L → L → Prop

variable {B L : Type*} (ctx : Context B L)

/-- The R³ seed gives a finite-energy cylindrical solution on ℝ³×Tᵐ. Inputs:
theorem_1_1_with_dissipation, CompactLocalBlowup, unitProductMeasure_probability. -/
def step1 : Prop :=
  ∀ t b, ctx.liftEnergy t (ctx.lift b) = ctx.volumeFactor * ctx.energy t b ∧ ctx.liftDissipation t
    (ctx.lift b) = ctx.volumeFactor * ctx.dissipation t b

/-- Preterminal comparison excludes global competitors for which the relative energy test is
justified. Inputs: S1, GlobalFiniteEnergySolution, CandidateProperties.not_global_agreement,
gronwall_zero. -/
def step2 : Prop :=
  ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v ∧
    ctx.relativeEnergyComparison (ctx.lift b) v

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v ∧
    ctx.relativeEnergyComparison (ctx.lift b) v

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  ∀ b, ctx.euclideanSeed b → ¬ ∃ v, ctx.globalCompetitor (ctx.lift b) v

/-- All-class exclusion follows exactly when the caller can justify comparison for every
proposed competitor of this seed. The comparison theorem remains a native input. -/
theorem fullTarget_of_comparison (restricted : step2 ctx)
    (compare : ∀ b, ctx.euclideanSeed b → ∀ v, ctx.globalCompetitor (ctx.lift b) v →
      ctx.relativeEnergyComparison (ctx.lift b) v) : fullTarget ctx := by
  intro b hb candidate
  obtain ⟨v, hv⟩ := candidate
  exact restricted b hb ⟨v, hv, compare b hb v hv⟩

end

end AttackOnStokes.Bridges.M9_6
