import FRONTIER10C.CFNodes

/-! A shared tail forces algebraic dependence between any two finite stages,
even for different codes. -/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false

private theorem cf_forbidden_pair {ι : Type} {v : ι → ℝ}
    (h : AlgebraicIndependent ℚ v) (i j : ι) (hij : i ≠ j)
    (hmem : ∀ E : IntermediateField ℚ ℝ, v j ∈ E → v i ∈ E) : False := by
  let E := IntermediateField.adjoin ℚ (v '' {j})
  have hj : v j ∈ E :=
    IntermediateField.subset_adjoin ℚ (v '' {j}) ⟨j, rfl, rfl⟩
  have hnot : i ∉ ({j} : Set ι) := fun he => hij (Set.mem_singleton_iff.mp he)
  have ht : Transcendental (↥E) (v i) :=
    (IntermediateField.transcendental_adjoin_iff
      (F := ℚ) (s := v '' {j}) (x := v i)).mpr (h.transcendental_adjoin hnot)
  let y : E := ⟨v i, hmem E hj⟩
  have hy : IsAlgebraic (↥E) (algebraMap (↥E) ℝ y) := isAlgebraic_algebraMap y
  exact ht hy

theorem cf_fixed_tail_dependent (a b : CFCode) (n m : ℕ) (τ : ℝ) :
    ¬ AlgebraicIndependent ℚ
      (fun i : Bool => if i then cfStage a τ n else cfStage b τ m) := by
  intro h
  refine cf_forbidden_pair h true false (by decide) ?_
  intro E hb
  exact (cfStage_mem a n τ E).mpr ((cfStage_mem b m τ E).mp hb)

theorem cf_fixed_tail_sequence_dependent (a : CFCode) (τ : ℝ) :
    ¬ AlgebraicIndependent ℚ (cfStage a τ) := by
  intro h
  refine cf_forbidden_pair h 0 1 (by decide) ?_
  intro E h₁
  exact (cfStage_mem a 0 τ E).mpr ((cfStage_mem a 1 τ E).mp h₁)

end
end FRONTIER10C.DTA
