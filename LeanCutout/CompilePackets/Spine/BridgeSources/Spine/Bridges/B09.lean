import Spine.Bridges.Prelude
import Spine.M07.Closure

/-! # B09 · Conditional native root assembly

Implementation brief: Spine/bridges/B09.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B09

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


/-- The existing finite-Gram and normal-flow premises stay attached to the same target. -/
def conclusion {A : Type*} (graph : X → Y) (target : A → Y) (a : A)
    (seed : X) (U : ℝ → X) (libraries : ℕ → TangentLibrary X) : Prop :=
  ContDiff ℝ 2 graph → IsCandidateOneNormalFlow graph (target a) seed U →
    CandidateOneFiniteGramPremise graph (target a) U libraries →
    (∀ u v, graph u = target a → graph v = target a → u = v) →
    ∃! u, graph u = target a

theorem ofNativePackage {A : Type*} (graph : X → Y) (target : A → Y) (a : A)
    (seed : X) (U : ℝ → X) (libraries : ℕ → TangentLibrary X) :
    conclusion graph target a seed U libraries :=
  candidateOne_finiteHorizonRegularity graph (target a) seed U libraries

end

end AttackOnStokes.Bridges.B09
