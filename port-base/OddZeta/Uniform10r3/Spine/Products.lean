import OddZeta.Uniform10r3.Spine.Pearson

/-! Two factorizations of the centered product D and its nonvanishing
outside the pole interval. -/

noncomputable section
namespace UniformOddZeta

theorem D_range (b : ℕ) (x : ℝ) :
    D b x = ∏ p ∈ Finset.range (2 * b + 1), (x - (b : ℝ) + (p : ℝ)) := by
  induction b with
  | zero => simp [D]
  | succ b ih =>
    have hmid :
        (∏ p ∈ Finset.range (2 * b + 1),
          (x - (↑(b + 1) : ℝ) + (↑(p + 1) : ℝ))) = D b x := by
      rw [ih]
      refine Finset.prod_congr rfl ?_
      intro p _
      push_cast
      ring
    symm
    rw [show 2 * (b + 1) + 1 = ((2 * b + 1) + 1) + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ', hmid, D_succ]
    push_cast
    ring

def outer (a b : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.Ico a b, (x - (↑(j + 1) : ℝ)) * (x + (↑(j + 1) : ℝ))

theorem D_factor (a b : ℕ) (x : ℝ) (hab : a ≤ b) :
    D b x = D a x * outer a b x := by
  unfold D outer
  rw [mul_assoc, Finset.prod_range_mul_prod_Ico _ hab]

theorem D_ne (b : ℕ) (x : ℝ) (hx : (b : ℝ) < |x|) : D b x ≠ 0 := by
  rw [D_range]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp hzero
  have hp' : p ≤ 2 * b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hlo : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hhi : (p : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hp'
  have hle : |x| ≤ (b : ℝ) := abs_le.mpr
    ⟨by linarith only [hhi, hzero], by linarith only [hlo, hzero]⟩
  exact (not_le.mpr hx) hle

end UniformOddZeta
