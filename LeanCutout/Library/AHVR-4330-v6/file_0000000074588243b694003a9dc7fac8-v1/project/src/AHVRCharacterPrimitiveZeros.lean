import AHVRCharacterCompletion

namespace AHVR.Character

variable {N : ℕ} [NeZero N]

/-- In the critical strip every primitive L-zero is a zero of the selected
entire completion. This direction uses the functional definitions alone. -/
theorem completion_eq_zero_of_LFunction_eq_zero {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hprim : χ.IsPrimitive) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : completion χ s = 0 := by
  have h1 : s ≠ 1 := by rintro rfl; simpa using hs1
  rw [completion_eq_factor_mul_LFunction χ hprim hs0 h1, hz, mul_zero]

end AHVR.Character
