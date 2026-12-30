import CollatzUniformPrefixBound.Spine.Block

/-! A uniform real tail estimate for the offset of a finite parity word.
Splitting off the last forward bit exposes the first inverse step. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem offset_last (n : ℕ) (f : ℕ → ℝ) :
    (∑ w : Word (n+1), f (offset w)) =
      ∑ w : Word n, (f (offset w) + f (2^n + 3 * offset w)) := by
  refine (word_split n 1 (fun _ x => f x)).trans ?_
  refine sum_congr rfl fun w _ => ?_
  rw [CollatzUniformPrefixBound.sum_cons 0]
  have hw (v : Word 0) : wt v = 0 := rfl
  have ho (v : Word 0) : offset v = 0 := rfl
  simp only [wt_head, offset_head, hw, ho, Bool.toNat_false, Bool.toNat_true,
    pow_zero, pow_one, add_zero, zero_add, mul_zero, mul_one, one_mul]
  simp [Word, Fintype.card_fun]

private def tailMass (n : ℕ) (z : ℝ) : ℝ :=
  ∑ w : Word n, if z * (2:ℝ)^n < (offset w : ℝ) then (1:ℝ) else 0

private theorem tail_step (n : ℕ) (z : ℝ) :
    tailMass (n+1) z = tailMass n (2*z) + tailMass n ((2*z-1)/3) := by
  unfold tailMass
  rw [offset_last n (fun x => if z * (2:ℝ)^(n+1) < (x:ℝ) then (1:ℝ) else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  have h0 : z * (2:ℝ)^(n+1) = 2*z * (2:ℝ)^n := by
    rw [pow_succ]
    ring
  have h1 : 2*z * (2:ℝ)^n < ((2^n + 3 * offset w : ℕ) : ℝ) ↔
      (2*z-1)/3 * (2:ℝ)^n < (offset w : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by norm_num : (0:ℝ) < 3),
      sub_mul, one_mul, sub_lt_iff_lt_add, mul_comm (offset w : ℝ) 3,
      add_comm (3 * (offset w : ℝ)) ((2:ℝ)^n)]
  simp only [h0, h1]

private theorem tail_envelope {z : ℝ} (hz : 2 ≤ z) :
    4/(2*z+2) + 4/((2*z-1)/3+2) ≤ 2 * (4/(z+2)) := by
  have h₀ : 0 < z+2 := by linarith
  have h₁ : 0 < 2*z+2 := by linarith
  have h₂ : 0 < 2*z+5 := by linarith
  have h₃ : 0 < (2*z-1)/3+2 := by linarith
  have hd : 4/((2*z-1)/3+2) = 12/(2*z+5) :=
    (div_eq_div_iff h₃.ne' h₂.ne').mpr (by ring)
  have he : 2 * (4/(z+2)) - (4/(2*z+2) + 12/(2*z+5)) =
      4*(z-2) / ((z+2)*(2*z+2)*(2*z+5)) := by
    field_simp [h₀.ne', h₁.ne', h₂.ne'] <;> ring
  apply sub_nonneg.mp
  rw [hd, he]
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz))
    (mul_pos (mul_pos h₀ h₁) h₂).le

private theorem tail_bound (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    tailMass n z ≤ (2:ℝ)^n * (4/(z+2)) := by
  induction n generalizing z with
  | zero =>
    simp [tailMass, offset, not_lt.mpr hz] <;> positivity
  | succ n ih =>
    rcases le_total z 2 with hs | hs
    · have h1 : (1:ℝ) ≤ 4/(z+2) :=
        (le_div_iff₀ (by positivity : 0 < z+2)).mpr (by linarith)
      calc
        _ ≤ ∑ _w : Word (n+1), (1:ℝ) := by
          unfold tailMass
          refine sum_le_sum fun w _ => ?_
          split <;> norm_num
        _ = (2:ℝ)^(n+1) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          simp [Word, Fintype.card_fun]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
    · rw [tail_step]
      calc
        _ ≤ (2:ℝ)^n * (4/(2*z+2)) + (2:ℝ)^n * (4/((2*z-1)/3+2)) :=
          add_le_add (ih (2*z) (by linarith)) (ih ((2*z-1)/3) (by linarith))
        _ = (2:ℝ)^n * (4/(2*z+2) + 4/((2*z-1)/3+2)) := by rw [mul_add]
        _ ≤ (2:ℝ)^n * (2 * (4/(z+2))) :=
          mul_le_mul_of_nonneg_left (tail_envelope hs) (by positivity)
        _ = _ := by rw [pow_succ, mul_assoc]

/-- The strict integer cutoff corresponds to real offset greater than eight. -/
theorem offset_bad (n : ℕ) :
    (∑ w : Word n, if 8 * 2^n < offset w then (1:ℝ) else 0) ≤
      (2:ℝ)^n * (2/5) := by
  have ht := tail_bound n 8 (by norm_num)
  rw [show (4:ℝ)/(8+2) = 2/5 by norm_num] at ht
  refine le_trans (le_of_eq ?_) ht
  unfold tailMass
  refine sum_congr rfl fun w _ => ?_
  have h : 8 * 2^n < offset w ↔ (8:ℝ) * 2^n < (offset w : ℝ) := by
    have hc : (((8 * 2^n : ℕ) : ℝ) < (offset w : ℝ)) ↔ 8 * 2^n < offset w :=
      Nat.cast_lt
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc.symm
  simp only [h]

end
end CollatzDeltaOne.ShortCut.Average
