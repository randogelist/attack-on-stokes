import Spine.M06.NormalFlow

/-! E07.05 exact frozen abstract conditional endpoint.
E07.06 family assembly with explicit orbit, packet and uniqueness hypotheses.
M01 actual Sobolev graph realization and O07 uniform native floor remain open.
This source is not an unconditional native NSE proof. -/
namespace AttackOnStokes
noncomputable section

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem candidateOne_finiteHorizonRegularity (graph : X → Y) (y : Y)
    (seed : X) (U : ℝ → X) (libraries : ℕ → TangentLibrary X) :
    GGH_CANDIDATE_1_FINITE_GRAM_COERCIVITY_CLOSURE graph y seed U libraries := by
  intro hg hf hp hu
  obtain ⟨x, hx⟩ := finiteGramCoercivity_targetHit graph y seed U libraries hg hf hp
  exact ⟨x, hx, fun z hz => hu z x hz hx⟩

/-- One calibrated context, with the original premises for each datum. -/
theorem allDatumConditionalClosures_imply_GGHAt
    {A : Type*} (graph : X → Y) (target : A → Y)
    (seed : A → X) (U : A → ℝ → X)
    (libraries : A → ℕ → TangentLibrary X)
    (hg : ContDiff ℝ 2 graph)
    (hf : ∀ a, IsCandidateOneNormalFlow graph (target a) (seed a) (U a))
    (hp : ∀ a, CandidateOneFiniteGramPremise graph (target a) (U a) (libraries a))
    (hu : ∀ (a : A) (x z : X), graph x = target a → graph z = target a → x = z) :
    GGHAt graph target := by
  intro a
  exact candidateOne_finiteHorizonRegularity graph (target a) (seed a) (U a)
    (libraries a) hg (hf a) (hp a) (hu a)

end
end AttackOnStokes
