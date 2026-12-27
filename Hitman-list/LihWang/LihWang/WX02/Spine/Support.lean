import LihWang.WX02.Spine.Matching
import LihWang.WX02.Spine.Bernstein
import Mathlib.Algebra.BigOperators.Fin

/-! Small active support. The three-row argument needs no certificate.
The six-row argument reduces to the five explicit Bernstein signs. -/

namespace LihWang.WX02
open Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

theorem transpose_half (h : HalfChord A.transpose) : HalfChord A := by
  intro t ht hu
  have he : line A.transpose t = line A t := by
    change ((1 - t) • J n + t • A).transpose.permanent = _
    rw [Matrix.permanent_transpose]
    rfl
  have h' := h t ht hu
  rwa [he, Matrix.permanent_transpose] at h'

theorem support_order (A : Matrix (Fin n) (Fin n) ℝ) : RowSupport A n :=
  ⟨univ, by simp, fun i h => (h (mem_univ i)).elim⟩

theorem quadratic_of_two (hn : 2 ≤ n) (hA : DS A) :
    0 ≤ coeff A 2 ∧ scale A ≤ 2 * coeff A 2 := by
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := cycle_quadratic hn hA
  have h₂ : 0 ≤ coeff A 2 := by
    refine nonneg_of_mul_nonneg_right ?_ (show 0 < 2 * ((n : ℝ) - 1) by linarith)
    rw [hq]
    exact mul_nonneg (Nat.cast_nonneg _) (scale_nonneg A)
  refine ⟨h₂, le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by linarith)⟩
  linarith only [hq, h₂]

/-- Keep the dependence on the cutoff in the signed cubic estimate. -/
theorem cubic_at_cutoff {N : ℝ} (hA : DS A) (hn : 3 ≤ n)
    (hN : 2 < N) (hn' : N ≤ (n : ℝ)) :
    -4 * coeff A 2 ≤ 3 * (N - 2) * coeff A 3 := by
  have hs := signed_cube_sum hA
  rw [scaled_square_sum (by omega) A] at hs
  have hm := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * (J n).permanent from mul_nonneg (by norm_num) (uniform_nonneg n))
  have hc : -4 * coeff A 2 ≤ 3 * ((n : ℝ) - 2) * coeff A 3 := by
    have hpos : 0 < (n : ℝ) * ((n : ℝ) - 1) :=
      mul_pos (by linarith only [hN, hn']) (by linarith only [hN, hn'])
    have hq := congrArg (fun x : ℝ => (n : ℝ) * x) (cycle_quadratic (by omega) hA)
    dsimp only [scale] at hq
    refine le_of_mul_le_mul_left ?_ hpos
    linarith only [cycle_cubic hn hA, hm, hq]
  rcases le_total 0 (coeff A 3) with hp | hp
  · have h2 := (quadratic_of_two (by omega) hA).1
    have h3 := mul_nonneg (show 0 ≤ 3 * (N - 2) by linarith only [hN]) hp
    linarith only [h2, h3]
  · exact hc.trans (mul_le_mul_of_nonpos_right (by linarith only [hn']) hp)

private theorem triple_aux {a b c : ℝ} (ha : -1 ≤ a) (h : a ≤ 0)
    (hs : a + b + c = 0) :
    -(a^2 + b^2 + c^2) ≤ 2 * (a^3 + b^3 + c^3) := by
  have he : c = -a - b := by linarith only [hs]
  rw [he]
  have h₁ := mul_nonneg (show 0 ≤ a + 1 by linarith only [ha]) (sq_nonneg a)
  have h₂ := mul_nonneg (show 0 ≤ 1 - 3*a by linarith only [h]) (sq_nonneg (a + 2*b))
  linarith only [h₁, h₂]

private theorem triple_cube {a b c : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) (hc : -1 ≤ c)
    (hs : a + b + c = 0) :
    -(a^2 + b^2 + c^2) ≤ 2 * (a^3 + b^3 + c^3) := by
  by_cases h : a ≤ 0
  · exact triple_aux ha h hs
  by_cases k : b ≤ 0
  · have H := triple_aux hb k (show b + a + c = 0 by linarith)
    linarith only [H]
  have H := triple_aux hc (by linarith) (show c + a + b = 0 by linarith)
  linarith only [H]

private theorem cubic_at_three {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : DS C) :
    0 ≤ 2 * coeff C 2 + 3 * coeff C 3 := by
  have hs : -(∑ i, ∑ j, X C i j ^ 2) ≤ 2 * (∑ i, ∑ j, X C i j ^ 3) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    have hx := X_row_sum hC i
    rw [Fin.sum_univ_three] at hx
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    exact triple_cube (X_lower hC i 0) (X_lower hC i 1) (X_lower hC i 2) hx
  rw [scaled_square_sum (by decide) C] at hs
  have hq := cycle_quadratic (by decide : 2 ≤ 3) hC
  have hc := cycle_cubic (by decide : 3 ≤ 3) hC
  have he := mul_le_mul_of_nonneg_left hs (uniform_nonneg 3)
  unfold scale at hq
  norm_num at hq hc he
  linarith only [hq, hc, he]

theorem cubic_half (hn : 2 ≤ n) (hA : DS A) :
    0 ≤ 2 * coeff A 2 + 3 * coeff A 3 := by
  have h₂ := (quadratic_of_two hn hA).1
  by_cases hn₂ : n = 2
  · rw [coeff_vanish (support_order A) (show n < 3 by omega)]
    linarith only [h₂]
  by_cases hn₃ : n = 3
  · subst n
    exact cubic_at_three hA
  have hr : (4 : ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
  have hq := cycle_quadratic hn hA
  have hc := cycle_cubic (by omega : 3 ≤ n) hA
  have hs := signed_cube_sum hA
  rw [scaled_square_sum (by omega) A] at hs
  have he := mul_le_mul_of_nonneg_left hs (uniform_nonneg n)
  unfold scale at hq
  have heq := congrArg (fun x : ℝ => (n : ℝ) * x) hq
  have hp : 0 < (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hr' : 0 ≤ ((n : ℝ) - 4) * n * (n - 1 : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine nonneg_of_mul_nonneg_right ?_ hp
  linarith only [mul_nonneg hr' h₂, hc, he, heq]

theorem three_rows (hn : 2 ≤ n) (hA : DS A) (hs : RowSupport A 3) : HalfChord A := by
  intro t ht hu
  have hb : bracket (coeff A) n t = coeff A 2 + (1 + t) * coeff A 3 := by
    unfold bracket
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [w_one]
    · intro k _ hne
      rw [coeff_vanish hs (show 3 < k + 3 by omega), mul_zero]
  have h₂ := (quadratic_of_two hn hA).1
  have h₃ := cubic_half hn hA
  have hpos : 0 ≤ coeff A 2 + (1 + t) * coeff A 3 := by
    have h₁ := mul_nonneg (show 0 ≤ 1 - 2*t by linarith) h₂
    have h₂' := mul_nonneg (show 0 ≤ 1 + t by linarith) h₃
    linarith only [h₁, h₂']
  apply sub_nonneg.mp
  rw [d, gap_identity, hb]
  exact mul_nonneg (mul_nonneg ht (by linarith)) hpos

/-- All positive orders, either orientation, no quadratic cutoff. -/
theorem three_active (hn : 1 ≤ n) (hA : DS A)
    (hs : RowSupport A 3 ∨ RowSupport A.transpose 3) : HalfChord A := by
  by_cases hn' : 2 ≤ n
  · rcases hs with hs | hs
    · exact three_rows hn' hA hs
    · exact transpose_half (three_rows hn' (ds_transpose hA) hs)
  rw [eq_J_of_one hn hA (support_order A) (by omega)]
  intro t _ _
  rw [line_uniform, d]
  exact le_of_eq (by ring)

/-- All five signs concern the unnormalized coefficients of the actual matrix. -/
def SixSigns (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ sixBernstein (coeff A) 0 ∧ 0 ≤ sixBernstein (coeff A) 1 ∧
  0 ≤ sixBernstein (coeff A) 2 ∧ 0 ≤ sixBernstein (coeff A) 3 ∧
  0 ≤ sixBernstein (coeff A) 4

private theorem truncate_six (hn : 3 ≤ n) (hs : RowSupport A 6) (t : ℝ) :
    line A t = ∑ k ∈ range 7, coeff A k * t ^ k := by
  rw [line_eq_sum]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
  intro k _ hk
  have hne : ¬ k < 7 := fun h => hk (Finset.mem_range.mpr h)
  rw [coeff_vanish hs (show 6 < k by omega), zero_mul]

theorem six_matrix_gap_of_three (hn : 3 ≤ n) (hs : RowSupport A 6) (t : ℝ) :
    (1 - t) * d n + t * A.permanent - line A t = sixChordGap (coeff A) t := by
  rw [d, ← line_zero A, ← line_one A, truncate_six hn hs 0, truncate_six hn hs 1,
    truncate_six hn hs t]
  unfold sixChordGap
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem six_matrix_gap (hn : 7 ≤ n) (hs : RowSupport A 6) (t : ℝ) :
    (1 - t) * d n + t * A.permanent - line A t = sixChordGap (coeff A) t :=
  six_matrix_gap_of_three (by omega) hs t

theorem six_margin (hn : 7 ≤ n) (hA : DS A) (hs : RowSupport A 6)
    (hc : SixSigns A) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    scale A * t * (1 - t) / 40000 ≤
      (1 - t) * d n + t * A.permanent - line A t := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  rw [six_matrix_gap hn hs]
  have he := (quadratic_of_two (by omega) hA).2
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he ht)
    (show 0 ≤ 1 - t by linarith)
  have hc' := sixChord_of_signs h0 h1 h2 h3 h4 ht hu
  linarith only [hmul, hc']

theorem six_rows_of_signs (hn : 7 ≤ n) (hA : DS A)
    (hs : RowSupport A 6) (hc : SixSigns A) : HalfChord A := by
  intro t ht hu
  apply sub_nonneg.mp
  have h₁ : 0 ≤ 1 - t := by linarith
  have h₂ := scale_nonneg A
  exact le_trans (by positivity) (six_margin hn hA hs hc ht hu)

end LihWang.WX02
