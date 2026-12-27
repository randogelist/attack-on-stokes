import LihWang.WX02.Spine.Support

/-! §§33, 36, 37. The small-order certificate inputs have the same
positive scalings as in the paper, up to a common matrix normalization.
Only the inequalities for the specified controls still have to be supplied. -/

noncomputable section
namespace LihWang.WX02
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def fourControl (g : ℕ → ℝ) (j : ℝ) : ℝ :=
  1000 * (4*(g 2+g 3+g 4) + j*(g 3+g 4) + j*(j-1)/2*g 4) - 4*g 2

def fiveControl (g : ℕ → ℝ) (j : ℝ) : ℝ :=
  20000 * (24*(g 2+g 3+g 4+g 5) + 4*j*(g 3+g 4+g 5) +
    j*(j-1)*(g 4+g 5) + j*(j-1)*(j-2)/2*g 5) - 24*g 2

def orderSixControl (g : ℕ → ℝ) : ℝ → ℝ :=
  scaledQuartic (600000 * (g 2+g 3+g 4+g 5+g 6) - g 2)
    (600000 * (g 3+g 4+g 5+g 6)) (600000 * (g 4+g 5+g 6))
    (600000 * (g 5+g 6)) (600000 * g 6)

def SmallSigns (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (n = 4 ∧ 0 ≤ fourControl (coeff A) 0 ∧ 0 ≤ fourControl (coeff A) 1 ∧
    0 ≤ fourControl (coeff A) 2) ∨
  (n = 5 ∧ 0 ≤ fiveControl (coeff A) 0 ∧ 0 ≤ fiveControl (coeff A) 1 ∧
    0 ≤ fiveControl (coeff A) 2 ∧ 0 ≤ fiveControl (coeff A) 3) ∨
  (n = 6 ∧ 0 ≤ orderSixControl (coeff A) 0 ∧ 0 ≤ orderSixControl (coeff A) 1 ∧
    0 ≤ orderSixControl (coeff A) 2 ∧ 0 ≤ orderSixControl (coeff A) 3 ∧
    0 ≤ orderSixControl (coeff A) 4)

/- Elevate the quadratic and cubic controls to the common quartic.
The weakest stability constant suffices for the qualitative conclusion. -/
set_option maxHeartbeats 1200000 in
theorem small_control (hA : DS A) (hs : SmallSigns A) :
    0 ≤ orderSixControl (coeff A) 0 ∧ 0 ≤ orderSixControl (coeff A) 1 ∧
    0 ≤ orderSixControl (coeff A) 2 ∧ 0 ≤ orderSixControl (coeff A) 3 ∧
    0 ≤ orderSixControl (coeff A) 4 := by
  rcases hs with ⟨hn,h0,h1,h2⟩ | ⟨hn,h0,h1,h2,h3⟩ | ⟨_,h⟩
  · have hq := (quadratic_of_two (by omega) hA).1
    have h5 := coeff_vanish (support_order A) (show n < 5 by omega)
    have h6 := coeff_vanish (support_order A) (show n < 6 by omega)
    unfold fourControl at h0 h1 h2
    unfold orderSixControl scaledQuartic
    refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num <;> linarith only [hq,h0,h1,h2,h5,h6]
  · have hq := (quadratic_of_two (by omega) hA).1
    have h6 := coeff_vanish (support_order A) (show n < 6 by omega)
    unfold fiveControl at h0 h1 h2 h3
    unfold orderSixControl scaledQuartic
    refine ⟨?_,?_,?_,?_,?_⟩ <;> norm_num <;> linarith only [hq,h0,h1,h2,h3,h6]
  · exact h

theorem small_margin (hA : DS A) (hs : SmallSigns A)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    scale A * t * (1-t) / 1000000 ≤ (1-t)*d n + t*A.permanent - line A t := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := small_control hA hs
  have hn : 4 ≤ n ∧ n ≤ 6 := by
    rcases hs with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  have hr : RowSupport A 6 := by
    obtain ⟨I,hI,he⟩ := support_order A
    exact ⟨I,hI.trans hn.2,he⟩
  have hb : 0 ≤ bernstein4 (orderSixControl (coeff A)) (2*t) :=
    bernstein4_nonneg h0 h1 h2 h3 h4 (by linarith) (by linarith)
  have ht' : 0 ≤ t*(1-t) := mul_nonneg ht (by linarith)
  have he := mul_nonneg ht' hb
  rw [orderSixControl, scaledQuartic_eval] at he
  have hq := cycle_quadratic (by omega) hA
  have hc : 3 * scale A ≤ 5 * coeff A 2 := by
    have hh := (quadratic_of_two (by omega) hA).1
    have h' : (n : ℝ) ≤ 6 := by exact_mod_cast hn.2
    have h'' : (4 : ℝ) ≤ n := by exact_mod_cast hn.1
    refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by linarith)
    linarith only [hq,mul_le_mul_of_nonneg_right h' hh]
  rw [six_matrix_gap_of_three (by omega) hr]
  unfold sixChordGap
  linarith only [he, mul_le_mul_of_nonneg_right hc ht']

theorem chord_of_small (hA : DS A) (hs : SmallSigns A) : HalfChord A := by
  intro t ht hu
  have h₁ : 0 ≤ 1-t := by linarith
  have h₂ := scale_nonneg A
  exact sub_nonneg.mp (le_trans (by positivity) (small_margin hA hs ht hu))

end LihWang.WX02
end
