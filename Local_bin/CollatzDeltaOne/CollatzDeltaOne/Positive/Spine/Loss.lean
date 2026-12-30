import CollatzDeltaOne.Positive.Spine.Cap
import CollatzDeltaOne.Positive.Spine.Cuts

/-!
The first loss at a new cut forces an excess of odd moves in the
middle block. A fixed middle block has mass at most cap p / 2^n
after summing out all the free final moves.
-/
noncomputable section
namespace CollatzDeltaOne.Positive
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/- Keep the two rational calculations independent of the word length. -/
private theorem fee_threshold : (1:ℝ) ≤ (3/2)^3 * (99/125)^5 := by
  calc
    _ ≤ (256767313473:ℝ) / 244140625000 := by norm_num
    _ = _ := by norm_num

private theorem fee_factor : (1 + 3/2:ℝ) * (99/125) = 2 * (99/100) := by
  calc
    _ = (99:ℝ) / 50 := by norm_num
    _ = _ := by norm_num

private def fee {n : ℕ} (w : Word n) : ℝ :=
  (3/2 : ℝ)^wt w * (99/125 : ℝ)^n

private theorem fee_nn {n : ℕ} (w : Word n) : 0 ≤ fee w := by
  unfold fee
  positivity

private theorem fee_large {n : ℕ} (w : Word n) (hw : ¬ 5*wt w ≤ 3*n) :
    1 ≤ fee w := by
  have hi : 3*n ≤ wt w*5 := by
    rw [Nat.mul_comm (wt w) 5]
    exact (lt_of_not_ge hw).le
  apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1) (fee_nn w)
    (by decide : (5:ℕ) ≠ 0)).mp
  unfold fee
  rw [one_pow, mul_pow, ← pow_mul (3/2 : ℝ) (wt w) 5, ← pow_mul (99/125 : ℝ) n 5]
  calc
    _ = (1:ℝ)^n := (one_pow n).symm
    _ ≤ ((3/2 : ℝ)^3 * (99/125)^5)^n :=
      pow_le_pow_left₀ zero_le_one fee_threshold n
    _ = (3/2 : ℝ)^(3*n) * (99/125)^(n*5) := by
      rw [mul_pow, ← pow_mul (3/2 : ℝ) 3 n, ← pow_mul (99/125 : ℝ) 5 n, Nat.mul_comm 5 n]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

private theorem fee_sum (n : ℕ) :
    (∑ w : Word n, fee w) = ((2:ℝ)*(99/100))^n := by
  unfold fee
  rw [← sum_mul, weight_moment, ← mul_pow, fee_factor]

private theorem free_cancel (x : ℝ) (n d : ℕ) :
    (2:ℝ)^d * (x / 2^(n+d)) = x / 2^n := by
  apply (eq_div_iff (by positivity : (2:ℝ)^n ≠ 0)).mpr
  rw [mul_comm ((2:ℝ)^d), mul_assoc, ← pow_add (2:ℝ) d n, Nat.add_comm d n]
  exact div_mul_cancel₀ _ (by positivity)

private theorem fee_cancel (x : ℝ) (n : ℕ) :
    ((2:ℝ)*(99/100))^n * (x / 2^n) = x * (99/100)^n := by
  rw [mul_comm (((2:ℝ)*(99/100))^n), mul_pow, ← mul_assoc,
    div_mul_cancel₀ x (by positivity : (2:ℝ)^n ≠ 0)]

private theorem join_offset (n d i j a b c : ℕ) :
    2^d * (2^n*a + 3^i*b) + 3^(j+i)*c =
      2^(n+d)*a + 3^i*(2^d*b + 3^j*c) := by
  rw [pow_add (3:ℕ) j i, pow_add (2:ℕ) n d, Nat.mul_add (2^d), Nat.mul_add (3^i),
    ← Nat.mul_assoc (2^d) (2^n), Nat.mul_comm (2^d) (2^n),
    Nat.mul_left_comm (2^d) (3^i), Nat.mul_comm (3^j) (3^i), Nat.mul_assoc (3^i) (3^j)]

private theorem fixed_middle {p n d y : ℕ} (hb : Fits p (n+d)) (hy : p*3^40 ≤ y)
    (w : Word n) :
    (∑ u ∈ good p, extend d (probe (n+d+p) y) (wt w + wt u)
      (2^n * offset u + 3^wt u * offset w)) ≤ cap p / 2^n := by
  unfold extend
  rw [sum_comm]
  calc
    _ ≤ ∑ _v : Word d, cap p / 2^(n+d) := by
      refine sum_le_sum ?_
      intro v _
      have hj : wt v + wt w ≤ n+d :=
        (Nat.add_le_add (wt_le v) (wt_le w)).trans_eq (Nat.add_comm d n)
      refine le_trans (le_of_eq ?_) (fixed_word hb hy (wt v + wt w)
        (2^d * offset w + 3^wt w * offset v) hj)
      refine sum_congr rfl fun u _ => ?_
      exact congrArg₂ (probe (n+d+p) y)
        (Nat.add_assoc (wt v) (wt w) (wt u)).symm
        (join_offset n d (wt u) (wt w) (offset u) (offset w) (offset v))
    _ = cap p / 2^n := by
      have hc : (Fintype.card (Word d) : ℝ) = (2:ℝ)^d := by
        simp [Word, Fintype.card_fun]
      rw [sum_const, card_univ, nsmul_eq_mul, hc, free_cancel]

private theorem lost_middle {p n d y : ℕ} (hb : Fits p (n+d)) (hy : p*3^40 ≤ y)
    (w : Word n) :
    (∑ u ∈ good p, lostAt (n+p) (extend d (probe (n+d+p) y)) (wt w + wt u)
      (2^n * offset u + 3^wt u * offset w)) ≤ fee w * (cap p / 2^n) := by
  have hu := fixed_middle hb hy w
  have hn : 0 ≤ cap p / 2^n := by unfold cap; positivity
  by_cases hw : 5*wt w ≤ 3*n
  · refine le_trans (le_of_eq ?_) (mul_nonneg (fee_nn w) hn)
    refine sum_eq_zero ?_
    intro u hu'
    have hh := good_bound (show Good u from (mem_filter.mp hu').2)
    unfold lostAt
    exact if_pos (by
      rw [Nat.mul_add 5 (wt w) (wt u), Nat.mul_add 3 n p, Nat.add_assoc (3*n) (3*p) 200]
      exact Nat.add_le_add hw hh)
  · refine le_trans ?_ (le_mul_of_one_le_left hn (fee_large w hw))
    refine le_trans ?_ hu
    refine sum_le_sum ?_
    intro u _
    unfold lostAt
    split
    · exact extend_nn (probe_nn _ _) _ _ _
    · exact le_rfl

private theorem lost_total {p n d y : ℕ} (hb : Fits p (n+d)) (hy : p*3^40 ≤ y) :
    readout p (extend n (lostAt (n+p) (extend d (probe (n+d+p) y)))) ≤
      cap p * (99/100:ℝ)^n := by
  unfold readout extend
  rw [sum_comm]
  calc
    _ ≤ ∑ w : Word n, fee w * (cap p / 2^n) :=
      sum_le_sum fun w _ => lost_middle hb hy w
    _ = _ := by rw [← sum_mul, fee_sum, fee_cancel]

theorem barrier_loss (p d y : ℕ) (hb : Fits p (d+1+d)) (hy : p*3^40 ≤ y) :
    cut (d+p) (d+1) y ≤ cut (d+p+1) d y + cap p * (99/100:ℝ)^(d+1) := by
  unfold cut
  rw [← Nat.add_assoc d (d+p) 1, add_right_comm d (d+p) 1,
    ← Nat.add_assoc (d+1) d p, extend_add d 1, read_split]
  refine add_le_add le_rfl ?_
  have hn : ∀ i x, 0 ≤ lostAt (d+p+1) (extend d (probe (d+1+d+p) y)) i x := by
    intro i x
    unfold lostAt
    split
    · exact le_rfl
    · exact extend_nn (probe_nn _ _) _ _ _
  refine (read_le p d _ (extend_nn hn 1)).trans ?_
  rw [← extend_add 1 d, Nat.add_comm 1 d, add_right_comm d p 1]
  exact lost_total hb hy

end CollatzDeltaOne.Positive
end
