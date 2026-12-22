import URHPivot.Spine.Reduction
import URHStage01.Spine.Arithmetic

/-! Apply the frozen row descent to the mixed rational Schur tests. -/
set_option autoImplicit false
namespace URHConditional.Pivot

open Registry TheEndOfRH LanglandsAssembly

/-- All reduced tests, without a lower-cutoff assumption on other rows. -/
def AllReduced (c : Code) : Prop :=
  ∀ n : ℕ, 8 ≤ n → ReducedTest c n

theorem basic_iff_all {c : Code} (h : Basic c) : Late c ↔ AllReduced c := by
  constructor
  · intro l n hn
    rcases h with rfl | ⟨D, rfl⟩
    · exact (zeta_reduced n hn).mp
        (StageOne.row_descent zeta StageOne.zeta_admissible.1 l (4*n)
          (by change 2 ≤ 4*n; omega))
    · exact (character_reduced D n hn).mp
        (StageOne.row_descent (dirichlet D) (StageOne.dirichlet_admissible D).1 l (4*n)
          (by change 2 ≤ 4*n; omega))
  · intro r
    exact late_of_reduced h (fun N =>
      ⟨max N 8, le_max_left _ _, r (max N 8) (le_max_right _ _)⟩)

theorem basic_iff_cofinal {c : Code} (h : Basic c) : Late c ↔ CofinalReduced c := by
  refine ⟨?_, late_of_reduced h⟩
  intro l N
  exact ⟨max N 8, le_max_left _ _, (basic_iff_all h).mp l _ (le_max_right _ _)⟩

/-- For the actual full catalogue, including the zeta anchor at index zero. -/
theorem stage01_iff_reduced {F : RHFamilyData} (P : Providers F) :
    Stage01 (full P) ↔
      (∀ k, Basic (full P k) → CofinalReduced (full P k)) ∧
      (∀ k, ¬ Basic (full P k) → Late (full P k)) := by
  constructor
  · intro h
    exact ⟨fun k hk => (basic_iff_cofinal hk).mp (h k), fun k _ => h k⟩
  · rintro ⟨low, other⟩
    exact stage01_of_reduced P low other

theorem anchor_required {F : RHFamilyData} (P : Providers F) (h : Stage01 (full P)) :
    AllReduced zeta.code :=
  (basic_iff_all (c := zeta.code) (.inl rfl)).mp (zeta_necessary P h)

end URHConditional.Pivot

#print axioms URHConditional.Pivot.basic_iff_all
#print axioms URHConditional.Pivot.stage01_iff_reduced
#print axioms URHConditional.Pivot.anchor_required
