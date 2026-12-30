import CollatzDeltaOne.Single.Prefix.Spine.Deadline
import CollatzDeltaOne.Single.Prefix.Spine.Criterion

/-! The finite test has no time quantifier. This equivalence uses the
r7 results and is independent of the persistent-class proof. -/
namespace CollatzDeltaOne.Single.Prefix
set_option autoImplicit false

theorem positive_iff_clocked :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ M : ℕ, 0 < M ∧ ∀ X : ℕ, test M X = true := by
  constructor
  · rintro ⟨δ,hd,_,ht⟩
    exact tests_of_rate hd (deadline_of_limit hd ht)
  · rintro ⟨M,hm,hM⟩
    apply positive_iff_uniform.mpr
    exact ⟨M,hm,fun X => ⟨deadline X,(test_iff M X).mp (hM X)⟩⟩

end CollatzDeltaOne.Single.Prefix
