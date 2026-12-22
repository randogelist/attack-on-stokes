import URHStage01.Spine.Arithmetic

/-! S01 for the frozen URHConditional.Registry.full.
The real coefficient bounds and the mixed integer inequalities are explicit.
The goal is the original cofinal Pass predicate. No analytic bridge enters. -/
set_option autoImplicit false
namespace URHConditional.StageOne
open Registry TheEndOfRH

theorem frozen (C : ℕ → Code) :
    PartA C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass (C r) m := Iff.rfl

theorem stage01_of_signs {F : RHFamilyData} (P : Providers F)
    (bounds : Sizes P) (signs : Signs P) : PartA (full P) :=
  (stage01_iff_signs P bounds).mpr signs

end URHConditional.StageOne

#print URHConditional.StageOne.stage01_of_signs
#print axioms URHConditional.StageOne.frozen
#print axioms URHConditional.StageOne.controlled_row
#print axioms URHConditional.StageOne.word_nonnegative
#print axioms URHConditional.StageOne.grid_nonnegative
#print axioms URHConditional.StageOne.excludes_late
#print axioms URHConditional.StageOne.full_descent
#print axioms URHConditional.StageOne.stage01_iff_signs
#print axioms URHConditional.StageOne.zeta_test_necessary
#print axioms URHConditional.StageOne.zeta_iff_test
#print axioms URHConditional.StageOne.dirichlet_iff_test
#print axioms URHConditional.StageOne.stage01_of_signs
