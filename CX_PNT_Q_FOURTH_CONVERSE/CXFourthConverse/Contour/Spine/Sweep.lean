import CXFourthConverse.Contour.Spine.Location
import CXFourthConverse.Contour.Spine.Recurrence

/-!
The selected ordinates control a fixed strip and its reflection.
Translate the reflected logarithmic derivative by two at a time.
The total cost on both horizontal sides and the moving left side
is bounded by a harmonic sum.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter
open scoped Topology

private def window (j : ℕ) (T : ℝ) (s : ℂ) : Prop :=
  (left j ≤ s.re ∧ s.re ≤ 3/2 ∧ |s.im| = T) ∨ western j T s

private theorem left_step (j : ℕ) : left (j+1) = left j - 2 := by
  simp only [left, Nat.cast_add, Nat.cast_one]
  ring

private theorem no_trivial_on_left {s : ℂ} (j : ℕ) (hl : s.re = left j) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hn : s.re ≤ 0 := by rw [hl, left]; linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨i, rfl⟩ := trivial_of_nonpos s hn hz
  have ht : (triv i).re = -2*((i:ℝ)+1) := by simp [triv]
  rw [left] at hl
  have he : (4:ℝ)*i + 4 = 4*j + 1 := by linarith only [ht, hl]
  have hi : 4*i + 4 = 4*j + 1 := by exact_mod_cast he
  omega

private theorem far_free (s : ℂ) (hs : s.re < 0) (hi : s.im ≠ 0) :
    riemannZeta s ≠ 0 := by
  intro h
  obtain ⟨i,rfl⟩ := trivial_of_nonpos s hs.le h
  exact hi (by simp [triv])

private theorem right_free (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs.le

private theorem window_free {j : ℕ} {T : ℝ} (ht : 2 ≤ T) (hf : sideFree T)
    {s : ℂ} (h : window j T s) :
    s.re ≤ 3/2 ∧ (s.im ≠ 0 ∨ s.re < 0) ∧ riemannZeta s ≠ 0 ∧ riemannZeta (1-s) ≠ 0 := by
  have hr : (1-s).re = 1 - s.re := by simp
  rcases h with ⟨_,hs,hi⟩ | ⟨hl,_⟩
  · have hn : s.im ≠ 0 := abs_pos.mp (by linarith only [hi, ht])
    refine ⟨hs, Or.inl hn, ?_, ?_⟩
    · rcases le_or_gt (-(1/2:ℝ)) s.re with hx | hx
      · exact hf s hx (by linarith) hi
      · exact far_free _ (by linarith) hn
    · rcases le_or_gt (1-s).re 3 with hx | hx
      · exact hf _ (by linarith) hx (by simpa using hi)
      · exact right_free _ (by linarith)
  · have hn : s.re < 0 := by rw [hl, left]; linarith [Nat.cast_nonneg (α := ℝ) j]
    exact ⟨by linarith, Or.inr hn, no_trivial_on_left j hl, right_free _ (by linarith)⟩

private theorem advance {s : ℂ} {j : ℕ} {T : ℝ} (ht : 2 ≤ T) (hf : sideFree T)
    (h : window (j+1) T s) (h' : window j T (s+2))
    (h₁ : (j:ℝ)+1 ≤ ‖s+1‖) (h₂ : (j:ℝ)+1 ≤ ‖s‖) :
    ‖symD s‖ ≤ ‖symD (s+2)‖ + 2 / ((j:ℝ)+1) := by
  obtain ⟨_,_,hz,hr⟩ := window_free ht hf h
  obtain ⟨ha,hb,hc,hd⟩ := window_free ht hf h'
  have he := symD_step (s+2) ha hb hc hd (by simpa using hz) (by simpa using hr)
  rw [add_sub_cancel_right, show s+(2:ℂ)-1 = s+1 by ring] at he
  rw [he]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  rw [norm_div, norm_div, norm_one]
  have hp : 0 < (j:ℝ)+1 := by positivity
  have hu := one_div_le_one_div_of_le hp h₁
  have hv := one_div_le_one_div_of_le hp h₂
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv]

private theorem sweep {T M : ℝ} (ht : 2 ≤ T) (hf : sideFree T)
    (hbase : ∀ s, window 0 T s → ‖symD s‖ ≤ M)
    (j : ℕ) (hj : (j:ℝ) ≤ T) (s : ℂ) (hs : window j T s) :
    ‖symD s‖ ≤ M + 2 * ∑ i ∈ Finset.range j, 1 / ((i:ℝ)+1) := by
  induction j generalizing s with
  | zero => simpa using hbase s hs
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    by_cases h0 : window 0 T s
    · exact (hbase s h0).trans (le_add_of_nonneg_right (by positivity))
    have step : window j T (s+2) ∧ (j:ℝ)+1 ≤ ‖s+1‖ ∧ (j:ℝ)+1 ≤ ‖s‖ := by
      have hre : (s+2).re = s.re+2 := by simp
      have him : (s+2).im = s.im := by simp
      rcases hs with ⟨hl,hu,hi⟩ | ⟨hl,hi⟩
      · have hx : s.re < -(1/2:ℝ) := by
          by_contra! h
          exact h0 (Or.inl ⟨by simpa [left] using h,hu,hi⟩)
        rw [left_step] at hl
        refine ⟨Or.inl ⟨by linarith, by linarith, by rw [him]; exact hi⟩, ?_, ?_⟩
        · refine le_trans ?_ (Complex.abs_im_le_norm (s+1))
          simpa only [Complex.add_im, Complex.one_im, add_zero] using
            (hj.trans (le_of_eq hi.symm))
        · exact (hj.trans (le_of_eq hi.symm)).trans (Complex.abs_im_le_norm _)
      · rw [left_step] at hl
        refine ⟨Or.inr ⟨by linarith, by rw [him]; exact hi⟩, ?_, ?_⟩
        · have hb := (neg_le_abs (s+1).re).trans (Complex.abs_re_le_norm (s+1))
          rw [Complex.add_re, Complex.one_re] at hb
          unfold left at hl
          linarith [Nat.cast_nonneg (α := ℝ) j]
        · have hb := (neg_le_abs s.re).trans (Complex.abs_re_le_norm s)
          unfold left at hl
          linarith [Nat.cast_nonneg (α := ℝ) j]
    have hstep := advance ht hf hs step.1 step.2.1 step.2.2
    have hprev : ‖symD (s+2)‖ ≤ M + 2 * ∑ i ∈ Finset.range j, 1 / ((i:ℝ)+1) := by
      apply ih <;> first | exact step.1 | linarith only [hj]
    rw [Finset.sum_range_succ]
    simp only [div_eq_mul_inv] at hstep hprev ⊢
    linarith only [hstep, hprev]

/-- The factor 2 counts the two reciprocal terms at each shift. -/
theorem horizontal_western {T M B : ℝ} (ht : 2 ≤ T) (hf : sideFree T)
    (hB : 0 ≤ B) (hr : ∀ s : ℂ, 3/2 ≤ s.re → ‖zD s‖ ≤ B)
    (hm : 0 ≤ M)
    (hh : ∀ s : ℂ, -(1/2:ℝ) ≤ s.re → s.re ≤ 3 → |s.im| = T → ‖zD s‖ ≤ M)
    (hv : ∀ s : ℂ, s.re = -(1/2:ℝ) → |s.im| ≤ T → ‖zD s‖ ≤ M)
    (k : ℕ) (hk : 1 ≤ k) (hkt : (k:ℝ) ≤ T) (s : ℂ)
    (hs : horizontal k T s ∨ western k T s) :
    ‖zD s‖ ≤ 2*M + 2*B + 2*(1+Real.log k) := by
  have hb : ∀ z, window 0 T z → ‖symD z‖ ≤ 2*M+B := by
    intro z hz
    unfold symD
    refine (norm_add_le _ _).trans ?_
    have hl : left 0 = -(1/2:ℝ) := by norm_num [left]
    have hre : (1-z).re = 1-z.re := by simp
    rcases hz with ⟨hlz,huz,hiz⟩ | ⟨hlz,hiz⟩
    · have h1 := hh z (by linarith) (by linarith) hiz
      have h2 := hh (1-z) (by linarith) (by linarith) (by simpa using hiz)
      linarith
    · have h1 := hv z (hlz.trans hl) hiz
      have h2 := hr (1-z) (by linarith)
      linarith
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  by_cases hx : -(1/2:ℝ) ≤ s.re
  · rcases hs with ⟨_,hu,hi⟩ | ⟨hl,hi⟩
    · linarith only [hh s hx (by linarith : s.re ≤ 3) hi, hm, hB, hlog]
    · unfold left at hl
      linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hw : window k T s := by
    rcases hs with ⟨hl,_,hi⟩ | h
    · exact Or.inl ⟨hl,by linarith,hi⟩
    · exact Or.inr h
  have hw' := sweep ht hf hb k hkt s hw
  have hsum : (∑ i ∈ Finset.range k, 1 / ((i:ℝ)+1)) ≤ 1 + Real.log k := by
    have H := GlobalTheory.PerronPsi.harm k
    rw [Finset.sum_range_succ'] at H
    simpa using H
  have hright := hr (1-s) (by rw [Complex.sub_re,Complex.one_re]; linarith)
  have he : zD s = symD s - zD (1-s) := by simp [symD]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith only [hright, hw', hsum]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
end
