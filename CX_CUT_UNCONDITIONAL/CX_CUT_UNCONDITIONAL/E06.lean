import CX_CUT_UNCONDITIONAL.Spine.RegistryWindow

/-! E06, the sixth conjunct of the frozen target. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicDivisor CubicMoment

theorem CX_CUT_E06 (S T : Registry) (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 29869) :
    |total (cut (UniversalRows S)) m -
      total (cut (UniversalRows T)) m| <
      (if m ≤ 28129 then (64 : ℝ) else 320) * (m : ℝ)^3 := by
  apply lt_of_le_of_lt (registry_difference_41 S T m lo hi)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr lo
  apply mul_lt_mul_of_pos_right _ (by positivity)
  split_ifs <;> norm_num

end CutConstruction
end
