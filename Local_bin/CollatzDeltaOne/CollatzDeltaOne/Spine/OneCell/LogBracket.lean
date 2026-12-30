import CollatzDeltaOne.Spine.Statement

/-! A rational lower approximation to log(4/3), with a uniform error bound. -/
namespace CollatzDeltaOne.OneCell
open Finset
set_option autoImplicit false

def logFloor (m : ℕ) : ℚ :=
  ∑ i ∈ range m, 1 / (3 * (m : ℚ) + (i : ℚ) + 1)

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hy : 0 < x + 1 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne',
      show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp <;> ring] at hl
  rw [Real.log_div hy.ne' hx.ne',
      show (x + 1) / x - 1 = 1 / x by field_simp <;> ring] at hu
  exact ⟨by linarith only [hl], hu⟩

theorem logFloor_bounds (m : ℕ) (hm : 0 < m) :
    0 ≤ (logFloor m : ℝ) ∧ (logFloor m : ℝ) ≤ Real.log (4/3) ∧
      Real.log (4/3) ≤ (logFloor m : ℝ) + 1 / (3 * (m : ℝ)) := by
  have hmp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  let x (i : ℕ) : ℝ := 3 * (m : ℝ) + (i : ℝ)
  let F (i : ℕ) := Real.log (x i)
  let G (i : ℕ) := F i + 1 / x i
  have hx (i : ℕ) : 0 < x i := by unfold x; positivity
  have hs (i : ℕ) : x (i+1) = x i + 1 := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_assoc]
  have hcast : (logFloor m : ℝ) = ∑ i ∈ range m, 1 / x (i+1) := by
    have hc := map_sum (Rat.castHom ℝ)
      (fun i : ℕ => 1 / (3 * (m : ℚ) + (i : ℚ) + 1)) (range m)
    simpa only [logFloor, Rat.coe_castHom, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, x, Nat.cast_add,
      Nat.cast_one, add_assoc] using hc
  have he : F m - F 0 = Real.log (4/3) := by
    unfold F
    rw [← Real.log_div (hx m).ne' (hx 0).ne']
    congr 1
    simp only [x, Nat.cast_zero, add_zero]
    field_simp <;> ring
  have hstep (i : ℕ) :
      1 / x (i+1) ≤ F (i+1) - F i ∧ G (i+1) - G i ≤ 1 / x (i+1) := by
    unfold G F
    rw [hs]
    obtain ⟨hl,hu⟩ := log_step (hx i)
    exact ⟨hl, by linarith only [hu]⟩
  have h₁ : (∑ i ∈ range m, 1 / x (i+1)) ≤ ∑ i ∈ range m, (F (i+1) - F i) :=
    sum_le_sum fun i _ => (hstep i).1
  have h₂ : (∑ i ∈ range m, (G (i+1) - G i)) ≤ ∑ i ∈ range m, 1 / x (i+1) :=
    sum_le_sum fun i _ => (hstep i).2
  rw [sum_range_sub, he] at h₁
  rw [sum_range_sub] at h₂
  rw [hcast]
  refine ⟨sum_nonneg (fun i _ => (one_div_pos.mpr (hx (i+1))).le), h₁, ?_⟩
  have hzero : x 0 = 3 * (m : ℝ) := by simp [x]
  unfold G at h₂
  rw [← hzero]
  linarith only [he, h₂, one_div_pos.mpr (hx m)]

end CollatzDeltaOne.OneCell
