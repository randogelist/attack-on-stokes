import OZDI.Spine.Specialization

namespace OZDI

-- The two coordinate families generate the same rational field when
-- mutually expressible by rational formulas. This receiving lemma handles
-- the triangular first and second jet identities, not the general field theorem.
theorem logJet_second_roundtrip (z a b : ℝ) (hz : z ≠ 0) :
    z * ((b / z - (a / z)^2) + (a / z)^2) = b := by
  rw [sub_add_cancel]
  field_simp

theorem logJet_first_roundtrip (z a : ℝ) (hz : z ≠ 0) :
    z * (a / z) = a := by
  field_simp

end OZDI
