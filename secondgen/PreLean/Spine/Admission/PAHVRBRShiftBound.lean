import PreLean.Spine.Admission.PAHVRBRShift

/-! A geometric estimate on the input tail controls all finite shift orders. -/

namespace Secondgen.Admission

theorem brBase_norm_le (m : ℕ) : ‖brBase m‖ ≤ 2 := by
  rw [brBase, Complex.norm_of_nonneg (add_nonneg zero_le_one (point_mem m).1)]
  linarith [(point_mem m).2]

/-- The starting index B works for every order d. Each step costs at most
a factor of four because the next input and the base each cost at most two. -/
theorem brShift_bound (u : ℕ → ℂ) (C a : ℝ) (ha : a ≤ 2) (B : ℕ)
    (h : ∀ N, B ≤ N → ‖u N‖ ≤ C * a ^ N) (d N : ℕ) (hN : B ≤ N) :
    ‖brShift d u N‖ ≤ C * 4 ^ d * a ^ N := by
  induction d generalizing N with
  | zero => simpa only [brShift, pow_zero, mul_one] using h N hN
  | succ d ih =>
    have hcur := ih N hN
    have hpos : 0 ≤ C * 4 ^ d * a ^ N := (norm_nonneg _).trans hcur
    have hnext := ih (N + 1) (hN.trans (Nat.le_succ N))
    rw [pow_succ a N, ← mul_assoc] at hnext
    rw [brShift]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc
      _ ≤ C * 4 ^ d * a ^ N * 2 + 2 * (C * 4 ^ d * a ^ N) :=
        add_le_add (hnext.trans (mul_le_mul_of_nonneg_left ha hpos))
          (mul_le_mul (brBase_norm_le _) hcur (norm_nonneg _) (by norm_num))
      _ = _ := by rw [pow_succ]; ring

end Secondgen.Admission
