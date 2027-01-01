import CollatzDeltaOne.PrimeTransfer.Prices.NarrowCap
import CollatzDeltaOne.Positive.Spine.Loss

/-!
The free suffix has length d and the middle block has length q+1.
Use the improved cap for their joint length. The barrier penalty only
depends on the middle block.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Narrow
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem legal_join {m y : ℕ} (hy : m*3^40 ≤ y)
    {w : Word m} (hw : w ∈ good m) (d j x : ℕ) :
    (2^(d+m)*y ≡ 2^d*offset w+3^wt w*x [MOD 3^(j+wt w)]) ↔
      Legal y w ∧ 2^d*point y w ≡ x [MOD 3^j] := by
  rw [pow_add (2:ℕ) d m, Nat.mul_assoc (2^d) (2^m) y,
    Nat.add_comm j (wt w), pow_add (3:ℕ) (wt w) j]
  have hl : (2^d*(2^m*y) ≡ 2^d*offset w+3^wt w*x [MOD 3^wt w * 3^j]) →
      Legal y w := by
    intro h
    have hh := h.of_dvd (dvd_mul_right (3^wt w) (3^j))
    have hz : 3^wt w*x ≡ 0 [MOD 3^wt w] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have ht := hh.trans (hz.add_left (2^d*offset w))
    rw [Nat.add_zero] at ht
    have hc : Nat.Coprime (3^wt w) (2^d) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one ht
  by_cases h : Legal y w
  · have he := point_eq hy (show w ∈ starts m y from mem_filter.mpr ⟨hw,h⟩)
    rw [he, Nat.mul_add, Nat.mul_left_comm (2^d) (3^wt w), and_iff_right h]
    constructor
    · intro hm
      have hx := Nat.ModEq.add_left_cancel' (2^d*offset w) hm
      exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^wt w ≠ 0) hx
    · intro hm
      exact (hm.mul_left' _).add_left _
  · exact iff_of_false (fun he => h (hl he)) (fun he => h he.1)

private theorem cut_term (m d y j x : ℕ) (hy : m*3^40 ≤ y) {w : Word m} (hw : w ∈ good m) :
    probe (d+m) y (j+wt w) (2^d*offset w+3^wt w*x) =
      if Legal y w then (3:ℝ)^wt w / 2^m * probe d (point y w) j x else 0 := by
  unfold probe
  by_cases h : Legal y w
  · rw [if_pos h]
    by_cases hz : 2^d*point y w ≡ x [MOD 3^j]
    · rw [if_pos ((legal_join hy hw d j x).mpr ⟨h,hz⟩), if_pos hz,
        pow_add (3:ℝ) j (wt w), pow_add (2:ℝ) d m,
        mul_comm ((3:ℝ)^wt w / 2^m) ((3:ℝ)^j / 2^d), div_mul_div_comm]
    · rw [if_neg (fun e => hz ((legal_join hy hw d j x).mp e).2), if_neg hz, mul_zero]
  · rw [if_neg h, if_neg (fun e => h ((legal_join hy hw d j x).mp e).1)]

theorem fixed_word {p y b : ℕ} (hb : Fits p b) (hy : p*3^40 ≤ y)
    (j x : ℕ) (hj : j ≤ b) :
    (∑ w ∈ good p, probe (b+p) y (j+wt w) (2^b*offset w+3^wt w*x)) ≤ cap p / 2^b := by
  let f (z : ℕ) := probe b z j x
  have hm (z : ℕ) : f (z % 3^j) = f z := by
    have hr := (Nat.mod_modEq z (3^j)).mul_left (2^b)
    have he : (2^b*(z % 3^j) ≡ x [MOD 3^j]) ↔ 2^b*z ≡ x [MOD 3^j] :=
      ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
    simp only [f,probe,he]
  have hs : (∑ z ∈ range (3^j), f z) ≤ (3:ℝ)^j / 2^b := by
    let T := (range (3^j)).filter (fun z => 2^b*z ≡ x [MOD 3^j])
    have hc : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro u hu v hv
      have ha := mem_filter.mp hu
      have hv' := mem_filter.mp hv
      have hcop : Nat.Coprime (3^j) (2^b) :=
        ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
      exact (Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
        (ha.2.trans hv'.2.symm)).eq_of_lt_of_lt (mem_range.mp ha.1) (mem_range.mp hv'.1)
    unfold f probe
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (show (T.card : ℝ) ≤ 1 by exact_mod_cast hc)
  have hfit := hb.2
  have hb' : Fits p j := ⟨hb.1, by omega⟩
  have hh := cap_sum hb' hy f (fun z => probe_nn _ _ _ _) hm
  calc
    _ = ∑ w ∈ starts p y, (3:ℝ)^wt w / 2^p * f (point y w) := by
      unfold starts
      rw [sum_filter]
      exact sum_congr rfl fun w hw => cut_term _ _ _ _ _ hy hw
    _ ≤ _ := hh.trans ((mul_le_mul_of_nonneg_left hs (by unfold cap; positivity)).trans_eq
      (by rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : (3:ℝ)^j ≠ 0)]))

private theorem fee_threshold : (1:ℝ) ≤ (3/2)^3 * (99/125)^5 := by norm_num

private theorem fee_factor : (1 + 3/2:ℝ) * (99/125) = 2 * (99/100) := by norm_num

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
  apply (pow_le_pow_iff_left₀ (zero_le_one : (0:ℝ) ≤ 1) (fee_nn w)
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

private theorem join_offset (n d i j a b c : ℕ) :
    2^d * (2^n*a + 3^i*b) + 3^(j+i)*c =
      2^(n+d)*a + 3^i*(2^d*b + 3^j*c) := by
  rw [pow_add (3:ℕ) j i, pow_add (2:ℕ) n d, Nat.mul_add (2^d), Nat.mul_add (3^i),
    ← Nat.mul_assoc (2^d) (2^n), Nat.mul_comm (2^d) (2^n),
    Nat.mul_left_comm (2^d) (3^i), Nat.mul_comm (3^j) (3^i), Nat.mul_assoc (3^i) (3^j), ← Nat.add_assoc]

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
      have hj : wt v + wt w ≤ n+d := by
        exact (Nat.add_le_add (wt_le v) (wt_le w)).trans_eq (Nat.add_comm d n)
      refine le_trans (le_of_eq ?_) (fixed_word hb hy (wt v + wt w)
        (2^d * offset w + 3^wt w * offset v) hj)
      refine sum_congr rfl fun u _ => ?_
      exact congrArg₂ (probe (n+d+p) y)
        (Nat.add_assoc (wt v) (wt w) (wt u)).symm
        (join_offset n d (wt u) (wt w) (offset u) (offset w) (offset v))
    _ = cap p / 2^n := by
      have hc : (Fintype.card (Word d) : ℝ) = (2:ℝ)^d := by
        simp [Word, Fintype.card_fun]
      rw [sum_const, card_univ, nsmul_eq_mul, hc, pow_add (2 : ℝ) n d]
      rw [← div_div, mul_comm ((2:ℝ)^d), div_mul_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]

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
    have he : 5 * (wt w + wt u) ≤ 3 * (n+p) +15 := by
      rw [Nat.mul_add, Nat.mul_add 3 n p, Nat.add_assoc]
      exact Nat.add_le_add hw hh
    exact if_pos he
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
    _ = _ := by
      rw [← sum_mul, fee_sum, mul_pow]
      rw [mul_comm _ (cap p / (2:ℝ)^n), ← mul_assoc, div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]

theorem barrier_loss (p d q y : ℕ) (hb : Fits p (q+1+d)) (hy : p*3^40 ≤ y) :
    cut (q+p) (d+1) y ≤ cut (q+p+1) d y + cap p * (99/100:ℝ)^(q+1) := by
  unfold cut
  rw [show d+1+(q+p) = q+1+d+p by ac_rfl, show d+(q+p+1) = q+1+d+p by ac_rfl,
    extend_add d 1, read_split]
  refine add_le_add le_rfl ?_
  have hn : ∀ i x, 0 ≤ lostAt (q+p+1) (extend d (probe (q+1+d+p) y)) i x := by
    intro i x
    unfold lostAt
    split
    · exact le_rfl
    · exact extend_nn (probe_nn _ _) _ _ _
  refine (read_le p q _ (extend_nn hn 1)).trans ?_
  rw [← extend_add 1 q, Nat.add_comm 1 q, show q+p+1 = q+1+p by ac_rfl]
  exact lost_total hb hy

#print axioms barrier_loss

end CollatzDeltaOne.Positive.Windows.Narrow
end
