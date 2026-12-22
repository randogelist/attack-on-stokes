import ZetaWord.Spine.Gram
import RHRedPrimeRoot.Spine.Radial
import URHPivot.Spine.Classify

/-! The literal zeta anchor of Stage 01. The other registry rows remain separate. -/
set_option autoImplicit false
namespace URHConditional.ZetaWord
open Registry TheEndOfRH

/-- Show the intermediate input to the AHVRPNT occurrence formula. -/
theorem zeta_gram_of_fixedBound (h : RHInterchange.FixedPrimeBound) :
    Positive (pick exactSample) :=
  exact_gram (RHInterchange.fromFixedBound h)

theorem zeta_exact_row (m : ℕ) (v : Fin m → ℝ) :
    0 ≤ quad (kernel exactSample) m v :=
  zeta_gram_of_fixedBound RHRedPrimeRoot.fixedBound m v

/-- Every eligible size, with the original rational LDL certificate. -/
theorem pass_zeta (m : ℕ) (hm : 2 ≤ m) : Pass zeta.code m :=
  pass_of_gram sum_node (zeta_gram_of_fixedBound RHRedPrimeRoot.fixedBound) m hm

theorem cofinal_zeta : Cofinal zeta :=
  fun M => ⟨max M 2, le_max_left _ _, pass_zeta _ (le_max_right _ _)⟩

theorem full_zero_pass {F : RHFamilyData} (P : Providers F) (m : ℕ) (hm : 2 ≤ m) :
    Pass (full P 0) m :=
  pass_zeta m hm

theorem stage01_row_zero {F : RHFamilyData} (P : Providers F) :
    ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass (full P 0) m :=
  cofinal_zeta

theorem reduced_zeta : Pivot.AllReduced zeta.code :=
  (Pivot.basic_iff_all (c := zeta.code) (.inl rfl)).mp cofinal_zeta

theorem zeta_integer_test : StageOne.Test zeta :=
  StageOne.zeta_iff_test.mp cofinal_zeta

/-- Exactly the remaining tail of the frozen catalogue, without provider hypotheses. -/
theorem stage01_iff_tail {F : RHFamilyData} (P : Providers F) :
    PartA (full P) ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ Pass (full P (r+1)) m := by
  constructor
  · exact fun h r => h (r+1)
  · intro h r
    cases r with
    | zero => exact stage01_row_zero P
    | succ r => exact h r

end URHConditional.ZetaWord

#print URHConditional.ZetaWord.pass_zeta
#print URHConditional.ZetaWord.cofinal_zeta
#print URHConditional.ZetaWord.stage01_row_zero
#print axioms RHRedPrimeRoot.fixedBound
#print axioms RHInterchange.fromFixedBound
#print axioms AHVR.PrimeReconstruction.HeatLink.all_occurrences
#print axioms URHConditional.ZetaWord.euler_node
#print axioms URHConditional.ZetaWord.arch_positive
#print axioms URHConditional.ZetaWord.exact_gram
#print axioms URHConditional.ZetaWord.sample_error_one
#print axioms URHConditional.ZetaWord.sample_limit
#print axioms URHConditional.ZetaWord.pass_of_gram
#print axioms URHConditional.ZetaWord.zeta_gram_of_fixedBound
#print axioms URHConditional.ZetaWord.zeta_exact_row
#print axioms URHConditional.ZetaWord.pass_zeta
#print axioms URHConditional.ZetaWord.cofinal_zeta
#print axioms URHConditional.ZetaWord.full_zero_pass
#print axioms URHConditional.ZetaWord.stage01_row_zero
#print axioms URHConditional.ZetaWord.reduced_zeta
#print axioms URHConditional.ZetaWord.zeta_integer_test
#print axioms URHConditional.ZetaWord.stage01_iff_tail
