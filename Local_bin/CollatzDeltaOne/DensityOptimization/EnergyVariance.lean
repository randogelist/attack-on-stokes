import CollatzDeltaOne.Positive.LadderScale

/-! A central interval for the weight of the intervening paired word. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def width (r : ℕ) : ℕ := 2^(Nat.log 2 r / 2 + 32)
def Inside (r l p : ℕ) : Prop := p ≤ l + width r ∧ l ≤ p + width r

private theorem variance (l : ℕ) :
    (∑ w : Word (2*l), ((wt w:ℝ)-l)^2) = (l:ℝ)/2 * 4^l := by
  induction l with
  | zero => simp [wt]
  | succ l ih =>
    rw [Nat.mul_succ 2 l]
    refine (sum_pairs (2*l) (fun w : Word (2*l+2) => ((wt w:ℝ)-↑(l+1:ℕ))^2)).trans ?_
    have he (w : Word (2*l)) :
        ((wt (pairCons false false w):ℝ)-↑(l+1:ℕ))^2 +
        ((wt (pairCons true false w):ℝ)-↑(l+1:ℕ))^2 +
        ((wt (pairCons false true w):ℝ)-↑(l+1:ℕ))^2 +
        ((wt (pairCons true true w):ℝ)-↑(l+1:ℕ))^2 =
        4 * ((wt w:ℝ)-l)^2 + 2 := by
      simp only [wt_pairCons,Bool.toNat_false,Bool.toNat_true]
      push_cast
      ring
    simp only [he]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, nsmul_eq_mul, card_univ]
    have hn : Fintype.card (Word (2*l)) = 4^l := by
      simp [Word, Fintype.card_fun, pow_mul] <;> norm_num
    rw [hn, pow_succ]
    push_cast
    ring

private theorem wide (r : ℕ) : (r:ℝ) * 2^60 ≤ (width r:ℝ)^2 := by
  have he : r * 2^60 ≤ (width r)^2 := by
    refine (Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le).trans ?_
    rw [width, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast he

theorem far_bound {l r : ℕ} (hl : l ≤ r) (S : Finset (Word (2*l)))
    (hs : ∀ w ∈ S, ¬ Inside r l (wt w)) :
    (S.card:ℝ) ≤ (1/2^60)*(4:ℝ)^l := by
  have hp : (0:ℝ) < (width r:ℝ)^2 := by unfold width; positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ∑ _w ∈ S, (width r:ℝ)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ S, ((wt w:ℝ)-l)^2 := by
      refine sum_le_sum ?_
      intro w hw
      have hh := hs w hw
      unfold Inside at hh
      push Not at hh
      rw [← sq_abs ((wt w:ℝ) - l)]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
      by_cases he : wt w ≤ l + width r
      · have hv : (wt w:ℝ) + (width r:ℝ) < l := by exact_mod_cast hh he
        exact le_trans (by linarith only [hv]) (neg_le_abs _)
      · have hv : (l:ℝ) + (width r:ℝ) < wt w := by exact_mod_cast (lt_of_not_ge he)
        exact le_trans (by linarith only [hv]) (le_abs_self _)
    _ ≤ ∑ w : Word (2*l), ((wt w:ℝ)-l)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = (l:ℝ)/2 * 4^l := variance l
    _ ≤ _ := by
      have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
        (by positivity : 0 ≤ (2:ℝ)^60)).trans (wide r)
      have hh : (l:ℝ)/2 ≤ (1/2^60) * (width r:ℝ)^2 := by
        linarith only [h,Nat.cast_nonneg (α := ℝ) l]
      exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (4:ℝ)^l)).trans_eq (by ring)
#print axioms far_bound

end CollatzDeltaOne.Positive.Sharp.Energy
end
