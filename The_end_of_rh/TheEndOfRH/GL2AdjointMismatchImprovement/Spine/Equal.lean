import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Moments

/-! Equality of the normalized fourth lifts at r and 2r. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement
open Filter
open scoped Topology

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {s : Prop}

theorem fourth_sum {a b : ℝ} (h : fourth a = fourth b) (hne : a ≠ b) : a+b = 3 := by
  have e : (a-b)*(a+b-3) = 0 := by
    unfold fourth at h
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne))

theorem double_gap {a b : ℝ} (h : fourth a = fourth b)
    (h₂ : fourth ((a-2)^2) = fourth ((b-2)^2)) (hne : a ≠ b) :
    a + b = 3 ∧ a*b = 1 ∧ (a-b)^2 = 5 := by
  have e := fourth_sum h hne
  have t : (a-2)^2 - (b-2)^2 = -(a-b) := by
    linear_combination (a-b) * e
  have hd : (a-2)^2 ≠ (b-2)^2 := by
    intro he
    rw [he, sub_self] at t
    exact hne (by linarith only [t])
  have e₂ := fourth_sum h₂ hd
  have hp : a*b = 1 := by
    have htwice : 2 * (a*b) = 2 := by
      linear_combination (a+b-1) * e - e₂
    linarith only [htwice]
  refine ⟨e, hp, ?_⟩
  linear_combination (a+b+3)*e - 4*hp

theorem TraceLaws.at_double (H : TraceLaws x y s) (hs : s) (i : ι) :
    fourth ((x i-2)^2) = fourth ((y i-2)^2) := by
  obtain ⟨j,hx,hy⟩ := H.double hs i
  rw [← hx, ← hy]
  exact H.equal hs j

theorem golden_pair {a b : ℝ} (e : a+b = 3) (q : (a-b)^2 = 5) :
    (a = (3 + Real.sqrt 5)/2 ∧ b = (3 - Real.sqrt 5)/2) ∨
    (a = (3 - Real.sqrt 5)/2 ∧ b = (3 + Real.sqrt 5)/2) := by
  have hr := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have he : (a-b-Real.sqrt 5)*(a-b+Real.sqrt 5) = 0 := by
    linear_combination q - hr
  rcases mul_eq_zero.mp he with h | h
  · left
    constructor <;> linarith only [e,h]
  · right
    constructor <;> linarith only [e,h]

theorem equal_indicators {a b : ℝ} (he : a ≠ b → (a-b)^2 = 5) :
    mismatch a b = (a-b)^2/5 ∧
    greater a b = (mismatch a b + (a-b)/Real.sqrt 5)/2 ∧
    greater b a = (mismatch a b - (a-b)/Real.sqrt 5)/2 := by
  have hr : 0 < Real.sqrt 5 := by positivity
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  rcases lt_trichotomy a b with h | h | h
  · have hq := he h.ne
    have eq : a-b = -Real.sqrt 5 := by
      have hh : (a-b-Real.sqrt 5)*(a-b+Real.sqrt 5) = 0 := by
        linear_combination hq - hsq
      have hn : a-b-Real.sqrt 5 ≠ 0 := ne_of_lt (by linarith only [h, hr])
      linarith only [(mul_eq_zero.mp hh).resolve_left hn]
    have hm : mismatch a b = 1 := by simp [mismatch, h.ne]
    have hl : greater a b = 0 := by simp [greater, not_lt.mpr h.le]
    have hg : greater b a = 1 := by simp [greater, h]
    rw [hm, hl, hg, hq, eq, neg_div, div_self hr.ne']
    norm_num
  · subst b
    simp [mismatch, greater]
  · have hq := he h.ne'
    have eq : a-b = Real.sqrt 5 := by
      have hh : (a-b-Real.sqrt 5)*(a-b+Real.sqrt 5) = 0 := by
        linear_combination hq - hsq
      have hn : a-b+Real.sqrt 5 ≠ 0 := ne_of_gt (by linarith only [h, hr])
      linarith only [(mul_eq_zero.mp hh).resolve_right hn]
    have hm : mismatch a b = 1 := by simp [mismatch, h.ne']
    have hg : greater a b = 1 := by simp [greater, h]
    have hl : greater b a = 0 := by simp [greater, not_lt.mpr h.le]
    rw [hm, hg, hl, hq, eq, div_self hr.ne']
    norm_num

theorem BX03_golden (H : TraceLaws x y s) (hs : s) (i : ι) (hne : x i ≠ y i) :
    (x i = (3 + Real.sqrt 5)/2 ∧ y i = (3 - Real.sqrt 5)/2) ∨
    (x i = (3 - Real.sqrt 5)/2 ∧ y i = (3 + Real.sqrt 5)/2) := by
  have h := double_gap (H.equal hs i) (H.at_double hs i) hne
  exact golden_pair h.1 h.2.2

theorem BX03 (H : TraceLaws x y s) (G : GramAt M x y s) (hs : s) :
    Moment M (fun i => mismatch (x i) (y i)) (2/5) ∧
    Moment M (fun i => greater (x i) (y i)) (1/5) ∧
    Moment M (fun i => greater (y i) (x i)) (1/5) := by
  have hi := fun i : ι =>
    equal_indicators (a := x i) (b := y i)
      (fun h => (double_gap (H.equal hs i) (H.at_double hs i) h).2.2)
  have hd : Moment M (fun i => mismatch (x i) (y i)) (2/5) := by
    apply (G.square.scale (1/5)).changeRow
    · intro i
      rw [(hi i).1]
      ring
    · norm_num
  refine ⟨hd, ?_, ?_⟩
  · apply ((hd.add (G.diff.scale (Real.sqrt 5)⁻¹)).scale (1/2)).changeRow
    · intro i
      rw [(hi i).2.1, div_eq_mul_inv (x i - y i)]
      ring
    · norm_num
  · apply ((hd.sub (G.diff.scale (Real.sqrt 5)⁻¹)).scale (1/2)).changeRow
    · intro i
      rw [(hi i).2.2, div_eq_mul_inv (x i - y i)]
      ring
    · norm_num

end GL2Improvement
end
