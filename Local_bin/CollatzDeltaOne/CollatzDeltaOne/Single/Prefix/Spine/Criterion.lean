import CollatzDeltaOne.Prefix
import CollatzDeltaOne.Single.Prefix.Spine.Witness

/-! The converse needs only the r7 existence theorem. In particular,
this equivalence is independent of the persistent class argument. -/
namespace CollatzDeltaOne.Single.Prefix
set_option autoImplicit false

theorem positive_iff_uniform :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔ UniformPrefix := by
  refine ⟨uniform_of_positive,?_⟩
  rintro ⟨M,hm,h⟩
  obtain ⟨δ,_,hu,ht⟩ := CollatzDeltaOne.prefix_limit
  have hl : 1 / (M:ℝ) ≤ δ := lower_of_witnesses hm h ht
  exact ⟨δ,(div_pos zero_lt_one (Nat.cast_pos.mpr hm)).trans_le hl,hu,ht⟩

end CollatzDeltaOne.Single.Prefix
