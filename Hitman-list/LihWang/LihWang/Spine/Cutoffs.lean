import LihWang.Spine.Bridge

/-! The three scalar thresholds applied to the concrete permanent. -/
noncomputable section
namespace LihWang
variable {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def ChordAt (A : Matrix (Fin n) (Fin n) ℝ) (α c : ℝ) : Prop :=
  Matrix.permanent (α • J n + (1 - α) • A) ≤
    α * (J n).permanent + (1 - α) * A.permanent -
    c * α * (1 - α) * scale A

theorem chord_of_bracket {α c : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1)
    (h : c * scale A ≤ bracket (coeff A) n (1-α)) : ChordAt A α c := by
  have he := gap_identity A (1-α)
  have he' := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (1-α) * α from mul_nonneg (sub_nonneg.mpr hα') hα)
  unfold line at he
  rw [show (1 : ℝ) - (1-α) = α by ring] at he
  unfold ChordAt
  linarith only [he, he']

theorem order64 {m : ℝ} (hr : 2 ≤ r) (hm : 16 ≤ m)
    (hn : m * (r : ℝ)^2 ≤ (n : ℝ)) : 64 ≤ (n : ℝ) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he := (mul_le_mul_of_nonneg_right hm (sq_nonneg (r : ℝ))).trans hn
  nlinarith only [he, hr', sq_nonneg ((r : ℝ)-2)]

theorem chord128 (hr : 2 ≤ r) (hs : RowSupport A r) (H : CycleInput A r)
    (hn : 128 * r^2 ≤ n) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ChordAt A α (3/10) := by
  have hd : 128 * (r : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha := quadratic_lower (order64 hr (by norm_num) hd) H
  have hg := geometric_of_cycles (q := 15/64) hr hs H (by norm_num) hd
    (by norm_num) (by norm_num)
  have hb := bracket_full n ha.1 hg (by norm_num) (by norm_num)
    (sub_nonneg.mpr hα') (by linarith)
  apply chord_of_bracket hα hα'
  norm_num at hb
  linarith only [ha.1, ha.2, hb]

theorem curvature128 (hr : 2 ≤ r) (hs : RowSupport A r) (H : CycleInput A r)
    (hn : 128 * r^2 ≤ n) {t : ℝ} (ht : |t| ≤ 1) :
    (3/5 : ℝ) * scale A ≤ formalD2 (coeff A) n t := by
  have hd : 128 * (r : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha := quadratic_lower (order64 hr (by norm_num) hd) H
  have hg := geometric_of_cycles (q := 15/64) hr hs H (by norm_num) hd
    (by norm_num) (by norm_num)
  linarith only [ha.2, curvature_bound n ha.1 hg ht]

theorem chord32 (hr : 2 ≤ r) (hs : RowSupport A r) (H : CycleInput A r)
    (hn : 32 * r^2 ≤ n) {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ChordAt A α (1/12) := by
  have hd : 32 * (r : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha := quadratic_lower (order64 hr (by norm_num) hd) H
  have hg := geometric_of_cycles (q := 15/32) hr hs H (by norm_num) hd
    (by norm_num) (by norm_num)
  have hb := bracket_full n ha.1 hg (by norm_num) (by norm_num)
    (sub_nonneg.mpr hα') (by linarith)
  apply chord_of_bracket hα hα'
  norm_num at hb
  linarith only [ha.1, ha.2, hb]

theorem chord16 (hr : 2 ≤ r) (hs : RowSupport A r) (hA : DS A) (H : CycleInput A r)
    (hn : 16 * r^2 ≤ n) {α : ℝ} (hα : 1/2 ≤ α) (hα' : α ≤ 1) :
    ChordAt A α (1/20) := by
  have hd : 16 * (r : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn64 := order64 hr le_rfl hd
  have ha := quadratic_lower hn64 H
  have hg := geometric_of_cycles (q := 2/3) hr hs H le_rfl hd
    (by norm_num) (by norm_num)
  have hb := bracket_half n ha.1 hg (cubic_lower hn64 hA H)
    (sub_nonneg.mpr hα') (by linarith)
  apply chord_of_bracket (by linarith) hα'
  linarith only [ha.2, hb]

theorem chord_uniform (n : ℕ) (α c : ℝ) : ChordAt (J n) α c := by
  have hv : scale (J n) = 0 := by simp [scale, variance]
  have he : α • J n + (1 - α) • J n = J n := by
    rw [← add_smul, show α + (1 - α) = 1 by ring, one_smul]
  unfold ChordAt
  rw [he, hv]
  exact le_of_eq (by ring)

theorem ds_transpose (hA : DS A) : DS A.transpose :=
  ⟨fun i j => hA.1 j i, hA.2.2, hA.2.1⟩

theorem chord_of_transpose {α c : ℝ} (h : ChordAt A.transpose α c) :
    ChordAt A α c := by
  have hv : variance A.transpose = variance A := by
    unfold variance
    rw [Finset.sum_comm] <;> rfl
  have he : α • J n + (1 - α) • A.transpose = (α • J n + (1 - α) • A).transpose := by
    rfl
  unfold ChordAt scale at h ⊢
  rw [he, Matrix.permanent_transpose, Matrix.permanent_transpose, hv] at h
  exact h

end LihWang
end
