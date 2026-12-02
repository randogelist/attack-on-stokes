import Spine.Bridges.Prelude
import Spine.Bridges.B07
import Spine.M06.NormalFlow
import Spine.M06.ScalarDecay

/-! # B08 · Normal-flow closure

Implementation brief: Spine/bridges/B08.md. Candidate source awaiting elaboration.
-/

namespace AttackOnStokes.Bridges.B08

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BigOperators ENNReal

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]


def conclusion (F : X → Y) (y : Y) (U velocity : ℝ → X) (L : ℝ → X →L[ℝ] Y)
    (z : ℝ → Y) (η : ℝ) : Prop :=
  let r := fun s => F (U s) - y
  let E := fun s => ‖r s‖ ^ 2 / 2
  let m := fun s => ⟪r s, L s ((L s).adjoint (z s))⟫_ℝ
  let α := η / (1 + ‖r 0‖)
  ContDiff ℝ 2 F → IsCandidateOneNormalFlow F y (U 0) U →
    (∀ s ≥ 0, L s = fderiv ℝ F (U s) ∧
      HasDerivWithinAt U (velocity s) (Set.Ici 0) s) →
    0 < η → (∀ s ≥ 0, L s ((L s).adjoint (z s)) + z s = r s ∧ η * ‖r s‖ ^ 2 ≤ m s) →
    (∀ s ≥ 0, HasDerivWithinAt E (-m s / (1 + ‖r s‖)) (Set.Ici 0) s ∧
      ‖r s‖ ≤ ‖r 0‖ * Real.exp (-α * s) ∧ ‖velocity s‖ ≤ ‖r s‖ / (2 * (1 + ‖r s‖))) ∧
    IntegrableOn (fun s => ‖velocity s‖) (Set.Ici (0 : ℝ)) ∧
    ∃ x, Filter.Tendsto U Filter.atTop (nhds x) ∧ F x = y ∧
      ∀ s ≥ 0, dist (U s) x ≤ ‖r 0‖ / (2 * α) * Real.exp (-α * s)

/-- Convert residual lifts into the registered finite-packet premise for the same orbit
and the same family of finite libraries. The library index may depend on certificate time. -/
theorem finiteGram_of_residualLifts (F : X → Y) (y : Y) (U : ℝ → X)
    (libraries : ℕ → TangentLibrary X)
    (dense : Dense (⋃ n, Set.range (libraries n).correction))
    (M : ℝ) (lifts : ∀ s ≥ 0, ∃ v : X, fderiv ℝ F (U s) v = F (U s) - y ∧
      ‖v‖ ≤ M * ‖F (U s) - y‖) : CandidateOneFiniteGramPremise F y U libraries := by
  let k : ℝ := 1 / (1 + M ^ 2)
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 1 + M ^ 2)).2
    nlinarith only [sq_nonneg M]
  have gap : k / 2 < k := by linarith
  refine ⟨k / 2, by positivity, gap.le.trans hk1, ?_⟩
  intro s hs
  obtain ⟨v, lift, bound⟩ := lifts s hs
  have h0 : (0 : X) ∈ ⋃ n, Set.range (libraries n).correction := by
    apply Set.mem_iUnion.mpr
    exact ⟨0, 0, by simp [TangentLibrary.correction]⟩
  obtain ⟨h, mem, score⟩ :=
    B07.exists_score_of_dense_lifts (fderiv ℝ F (U s)) dense h0 lift bound gap
  obtain ⟨n, c, rfl⟩ := Set.mem_iUnion.mp mem
  exact ⟨n, c, score⟩

/-- A global certificate orbit with uniformly bounded residual lifts hits its target. -/
theorem targetHit_of_residualLifts (F : X → Y) (y : Y) (seed : X) (U : ℝ → X)
    (libraries : ℕ → TangentLibrary X) (smooth : ContDiff ℝ 2 F)
    (flow : IsCandidateOneNormalFlow F y seed U)
    (dense : Dense (⋃ n, Set.range (libraries n).correction))
    (M : ℝ) (lifts : ∀ s ≥ 0, ∃ v : X, fderiv ℝ F (U s) v = F (U s) - y ∧
      ‖v‖ ≤ M * ‖F (U s) - y‖) : ∃ x : X, F x = y :=
  finiteGramCoercivity_targetHit F y seed U libraries smooth flow
    (finiteGram_of_residualLifts F y U libraries dense M lifts)

end

end AttackOnStokes.Bridges.B08
