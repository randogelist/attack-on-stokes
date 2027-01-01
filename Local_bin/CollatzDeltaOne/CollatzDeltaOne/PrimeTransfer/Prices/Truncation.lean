import CollatzDeltaOne.PrimeTransfer.Prices.SliceSplit
import CollatzUniformPrefixBound.Spine.CarryAtom
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Clip the affine offsets in a fixed weight slice. The full first moment gives
the discarded count. For the retained sum split off k final bits. Their own
offset is paid at the largest atom of the preceding binomial distribution.
When the final weight is at most 3k/5 the preceding offset is damped. All
other final words are charged the clipping threshold and a binomial tail.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.Refined.Truncation
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def kept (n b j : ℕ) : Finset (Word b) :=
  (slice b j).filter fun w => (offset w : ℝ) ≤ (n:ℝ)^8 * 2^b

def dropped (n b j : ℕ) : Finset (Word b) :=
  (slice b j).filter fun w => ¬ (offset w : ℝ) ≤ (n:ℝ)^8 * 2^b

theorem partition (n b j : ℕ) : kept n b j ∪ dropped n b j = slice b j := by
  ext w
  simp only [kept, dropped, mem_union, mem_filter]
  tauto

theorem disjoint (n b j : ℕ) : Disjoint (kept n b j) (dropped n b j) := by
  refine disjoint_left.mpr ?_
  intro w hu hv
  exact (mem_filter.mp hv).2 (mem_filter.mp hu).2

private def balance (b j : ℕ) : ℝ :=
  ∑ w : Word b, ((if j ≤ wt w then (3:ℝ)^wt w else 0) -
    (if wt w = j then (offset w : ℝ) else 0))

private theorem balance_step (b j : ℕ) :
    balance (b+1) (j+1) = 2 * balance b (j+1) + 2 * balance b j := by
  unfold balance
  rw [CollatzUniformPrefixBound.sum_cons, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  simp only [wt_head, offset_head, Bool.toNat_false, Bool.toNat_true,
    mul_zero, mul_one, add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, pow_succ, Nat.add_right_cancel_iff]
  split_ifs <;> first | omega | ring

private theorem offset_at_zero {b : ℕ} (w : Word b) (hw : wt w = 0) :
    offset w = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [wt] at hw
    have hu : wt (Fin.tail w) = 0 := by omega
    have hv : (w 0).toNat = 0 := by omega
    rw [offset, ih (Fin.tail w) hu, hv, mul_zero, mul_zero, add_zero]

private theorem balance_nonneg (b j : ℕ) : 0 ≤ balance b j := by
  have base (n i : ℕ) (hz : ∀ w : Word n, wt w = i → offset w = 0) :
      0 ≤ balance n i := by
    unfold balance
    refine sum_nonneg ?_
    intro w _
    have he : (if wt w = i then (offset w : ℝ) else 0) = 0 := by
      by_cases hw : wt w = i
      · rw [if_pos hw, hz w hw, Nat.cast_zero]
      · exact if_neg hw
    rw [he, sub_zero]
    split <;> positivity
  induction b generalizing j with
  | zero => exact base 0 j (fun _ _ => rfl)
  | succ b ih =>
    cases j with
    | zero => exact base (b+1) 0 (fun w hw => offset_at_zero w hw)
    | succ j =>
      rw [balance_step]
      exact add_nonneg (mul_nonneg (by norm_num) (ih (j+1)))
        (mul_nonneg (by norm_num) (ih j))

private theorem offset_slice_bound (b j : ℕ) :
    (∑ w ∈ slice b j, (offset w : ℝ)) ≤ (4:ℝ)^b := by
  have hb := balance_nonneg b j
  rw [balance, sum_sub_distrib] at hb
  rw [CollatzUniformPrefixBound.slice, sum_filter]
  refine (sub_nonneg.mp hb).trans ?_
  calc
    _ ≤ ∑ w : Word b, (3:ℝ)^wt w := by
      refine sum_le_sum ?_
      intro w _
      split
      · exact le_rfl
      · positivity
    _ = _ := by rw [weight_moment, show (1:ℝ)+3 = 4 by norm_num]

private theorem square_two (m : ℕ) : (2:ℝ)^m * 2^m = 4^m := by
  rw [← mul_pow, show (2:ℝ)*2 = 4 by norm_num]

theorem dropped_div {n b : ℕ} (hn : 10^19 ≤ n) (j : ℕ) :
    ((dropped n b j).card:ℝ) ≤ (2:ℝ)^b / (n:ℝ)^8 := by
  have hn0 : 0 < n := by omega
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^b by positivity)
  rw [mul_assoc, square_two]
  calc
    _ = ∑ _w ∈ dropped n b j, (n:ℝ)^8 * 2^b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ dropped n b j, (offset w : ℝ) :=
      sum_le_sum fun _ hw => (lt_of_not_ge (mem_filter.mp hw).2).le
    _ ≤ ∑ w ∈ slice b j, (offset w : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := offset_slice_bound b j

theorem dropped_le {n b : ℕ} (hn : 10^19 ≤ n) (j : ℕ) :
    (n:ℝ)^8 * ((dropped n b j).card:ℝ) ≤ (2:ℝ)^(b+216) := by
  have hn0 : 0 < n := by omega
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^8)).mp (dropped_div (b := b) hn j)).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right b 216))

private theorem choose_atom (t i : ℕ) :
    (Nat.choose t i : ℝ) * Real.sqrt (((t/2:ℕ):ℝ)+1) ≤ (2:ℝ)^t := by
  let l := t/2
  have he (j : ℕ) :
      (Nat.choose (2*l) j : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^(2*l) := by
    have hh := slice_atom l j
    rw [slice_card, le_div_iff₀ (by positivity)] at hh
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact hh
  change (Nat.choose t i : ℝ) * Real.sqrt ((l:ℝ)+1) ≤ (2:ℝ)^t
  rcases (show t = 2*l ∨ t = 2*l+1 by unfold l; omega) with ht | ht
  · rw [ht]
    exact he i
  · rw [ht, pow_succ]
    cases i with
    | zero =>
      have hh := he 0
      rw [Nat.choose_zero_right] at hh ⊢
      exact hh.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
    | succ i =>
      rw [Nat.choose_succ_succ' (2*l) i, Nat.cast_add, add_mul, mul_two]
      exact add_le_add (he i) (he (i+1))

private theorem fee_threshold : (1:ℝ) ≤ (3/2)^3 * (491/625)^5 := by norm_num

private theorem fee_factor : (1 + 3/2:ℝ) * (491/625) = 2 * (491/500) := by norm_num

private def fee {n : ℕ} (w : Word n) : ℝ :=
  (3/2 : ℝ)^wt w * (491/625 : ℝ)^n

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
  rw [one_pow, mul_pow, ← pow_mul (3/2 : ℝ) (wt w) 5, ← pow_mul (491/625 : ℝ) n 5]
  calc
    _ = (1:ℝ)^n := (one_pow n).symm
    _ ≤ ((3/2 : ℝ)^3 * (491/625)^5)^n :=
      pow_le_pow_left₀ zero_le_one fee_threshold n
    _ = (3/2 : ℝ)^(3*n) * (491/625)^(n*5) := by
      rw [mul_pow, ← pow_mul (3/2 : ℝ) 3 n, ← pow_mul (491/625 : ℝ) 5 n, Nat.mul_comm 5 n]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

private theorem fee_sum (n : ℕ) :
    (∑ w : Word n, fee w) = ((2:ℝ)*(491/500))^n := by
  unfold fee
  rw [← sum_mul, weight_moment, ← mul_pow, fee_factor]

private theorem scale3 {a p : ℕ} (h : 8*a ≤ 5*p) : (3:ℕ)^a ≤ 2^p := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (5:ℕ) ≠ 0)).mp
  calc
    _ = ((3:ℕ)^5)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^8)^a := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p 5]
      exact Nat.pow_le_pow_right (by decide) h

private theorem ordinary_factor {k : ℕ} (hk : 24000 ≤ k) (v : Word k)
    (hv : 5 * wt v ≤ 3*k) : (3:ℝ)^wt v ≤ 2^k / 2^24 := by
  rw [le_div_iff₀ (by positivity)]
  have he := Nat.mul_le_mul_right (2^24) (scale3 (a := wt v) (p := k-24) (by omega))
  rw [← pow_add, Nat.sub_add_cancel (by omega : 24 ≤ k)] at he
  exact_mod_cast he

private theorem tail {n k : ℕ} (hn : 0 < n) (hk : 24000 ≤ k)
    (h : n ≤ 2^34*(k+1)^2) :
    (n:ℝ)^8 * (491/500:ℝ)^k ≤ 1 / 2^24 := by
  have hk' : (24000:ℝ) ≤ k := by exact_mod_cast hk
  have h' : (n:ℝ) ≤ 2^34*((k:ℝ)+1)^2 := by exact_mod_cast h
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn : (0:ℝ) < n) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1)/2^16)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at ht
  have hd := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 491/500)
  have he := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_one, Real.log_pow,
    Real.log_pow, Real.log_pow]
  simp only [Nat.cast_ofNat] at hlog ht ⊢
  linarith only [hk', hlog, ht, he, Real.log_two_lt_d9]

private theorem lengths {n a b : ℕ} (hn : 10^19 ≤ n) (ha : a = n/5) (hab : a+b=n) :
    ∃ l k : ℕ, b = l+k ∧ 24000 ≤ k ∧ n ≤ 2^34*(k+1)^2 ∧
      72000 * (k:ℝ) ≤ Real.sqrt (((l/2:ℕ):ℝ)+1) := by
  let k := Nat.sqrt n / 2^17
  have hu : n ≤ 2^34*(k+1)^2 := by
    have hs : Nat.sqrt n + 1 ≤ 2^17 * (k+1) := by unfold k; omega
    refine (Nat.lt_succ_sqrt' n).le.trans ((Nat.pow_le_pow_left hs 2).trans_eq ?_)
    rw [mul_pow, ← pow_mul]
  have hk : 24000 ≤ k := by
    by_contra ht
    have hlim := hu.trans (Nat.mul_le_mul_left (2^34)
      (Nat.pow_le_pow_left (show k+1 ≤ 24000 by omega) 2))
    exact (by decide : ¬ (10:ℕ)^19 ≤ 2^34*24000^2) (hn.trans hlim)
  have hd : 2^34 * k^2 ≤ n := by
    have h₁ : k*2^17 ≤ Nat.sqrt n := Nat.div_mul_le_self _ _
    exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul h₁ h₁).trans (Nat.sqrt_le n))
  have hk2 : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hsize : (72000*k)^2 ≤ (b-k)/2+1 := by
    rw [mul_pow]
    change 5184000000 * k^2 ≤ (b-k)/2+1
    omega
  refine ⟨b-k, k, by omega, hk, hu, Real.le_sqrt_of_sq_le ?_⟩
  exact_mod_cast hsize

private def item (n b j i x : ℕ) : ℝ :=
  if i = j then if (x:ℝ) ≤ (n:ℝ)^8 * 2^b then (x:ℝ) else 0 else 0

private theorem item_le {l k : ℕ} (hk : 24000 ≤ k) (n j : ℕ) (u : Word l) (v : Word k) :
    item n (l+k) j (wt u + wt v) (2^l * offset v + 3^wt v * offset u) ≤
      (if wt u = j-wt v then (2:ℝ)^l * (offset v : ℝ) +
        (2^k / 2^24) * (offset u : ℝ) else 0) +
      (n:ℝ)^8 * 2^(l+k) * fee v := by
  have hf : 0 ≤ (n:ℝ)^8 * 2^(l+k) * fee v :=
    mul_nonneg (by positivity) (fee_nn v)
  have hc : 0 ≤ (if wt u = j-wt v then (2:ℝ)^l * (offset v : ℝ) +
        (2^k / 2^24) * (offset u : ℝ) else 0) := by split <;> positivity
  unfold item
  split
  · rename_i hweight
    split
    · rename_i hclip
      by_cases hv : 5 * wt v ≤ 3*k
      · refine le_trans ?_ (le_add_of_nonneg_right hf)
        rw [if_pos (show wt u = j-wt v by omega)]
        push_cast
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (ordinary_factor hk v hv) (Nat.cast_nonneg _))
      · exact hclip.trans ((le_mul_of_one_le_right
          (by positivity : 0 ≤ (n:ℝ)^8 * 2^(l+k)) (fee_large v hv)).trans
          (le_add_of_nonneg_left hc))
    · exact add_nonneg hc hf
  · exact add_nonneg hc hf

private theorem card_words (l : ℕ) :
    (Fintype.card (Word l) : ℝ) = 2^l := by
  simp [Word, Fintype.card_fun]

private theorem column {l k : ℕ} (hk : 24000 ≤ k)
    (hs : 72000 * (k:ℝ) ≤ Real.sqrt (((l/2:ℕ):ℝ)+1))
    (n j : ℕ) (v : Word k) :
    (∑ u : Word l,
      item n (l+k) j (wt u + wt v) (2^l * offset v + 3^wt v * offset u)) ≤
      (2:ℝ)^l / (72000 * (k:ℝ)) * (2^l * (offset v : ℝ)) +
        (2^k / 2^24) * 4^l +
        (2:ℝ)^l * ((n:ℝ)^8 * 2^(l+k) * fee v) := by
  have hk0 : 0 < k := by omega
  have hcard : ((slice l (j-wt v)).card:ℝ) ≤ (2:ℝ)^l / (72000 * (k:ℝ)) := by
    rw [slice_card, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans (choose_atom _ _)
  calc
    _ ≤ ∑ u : Word l,
        ((if wt u = j-wt v then (2:ℝ)^l * (offset v : ℝ) +
          (2^k / 2^24) * (offset u : ℝ) else 0) +
          (n:ℝ)^8 * 2^(l+k) * fee v) := sum_le_sum (fun u _ => item_le hk n j u v)
    _ = ((slice l (j-wt v)).card:ℝ) * (2^l * (offset v : ℝ)) +
        (2^k / 2^24) * (∑ u ∈ slice l (j-wt v), (offset u : ℝ)) +
        (2:ℝ)^l * ((n:ℝ)^8 * 2^(l+k) * fee v) := by
      rw [sum_add_distrib, ← sum_filter]
      unfold CollatzUniformPrefixBound.slice
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        sum_const, card_univ, nsmul_eq_mul, card_words]
    _ ≤ _ := add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right hcard (by positivity))
      (mul_le_mul_of_nonneg_left (offset_slice_bound _ _) (by positivity))) le_rfl

private theorem clipped {n l k : ℕ} (hn : 0 < n) (hk : 24000 ≤ k)
    (hu : n ≤ 2^34*(k+1)^2)
    (hs : 72000 * (k:ℝ) ≤ Real.sqrt (((l/2:ℕ):ℝ)+1)) (j : ℕ) :
    (∑ w ∈ kept n (l+k) j, (offset w : ℝ)) ≤ (4:ℝ)^(l+k) / 2^18 := by
  have hk0 : 0 < k := by omega
  have hoff : (∑ v : Word k, (offset v : ℝ)) = (k:ℝ) * 4^k / 4 := by
    linarith only [offset_moment k]
  have hsmall : (1:ℝ) / (72000 * 4) + 1 / 2^24 + (n:ℝ)^8 * (491/500:ℝ)^k ≤
      1 / 2^18 := by linarith only [tail hn hk hu]
  calc
    _ = ∑ w : Word (l+k), item n (l+k) j (wt w) (offset w) := by
      rw [kept, sum_filter, CollatzUniformPrefixBound.slice, sum_filter] <;> rfl
    _ = ∑ v : Word k, ∑ u : Word l,
        item n (l+k) j (wt u + wt v) (2^l * offset v + 3^wt v * offset u) := by
      rw [word_split l k (item n (l+k) j), sum_comm]
    _ ≤ ∑ v : Word k, ((2:ℝ)^l / (72000 * (k:ℝ)) * (2^l * (offset v : ℝ)) +
        (2^k / 2^24) * 4^l + (2:ℝ)^l * ((n:ℝ)^8 * 2^(l+k) * fee v)) :=
      sum_le_sum (fun v _ => column hk hs n j v)
    _ = (4:ℝ)^(l+k) * (1 / (72000 * 4) + 1 / 2^24 + (n:ℝ)^8 * (491/500:ℝ)^k) := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, card_words,
        ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hoff, fee_sum,
        mul_pow (2:ℝ) (491/500) k, pow_add (2:ℝ) l k, pow_add (4:ℝ) l k,
        ← square_two l, ← square_two k]
      field_simp <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (4:ℝ)^(l+k))).trans_eq
      (by ring)

theorem kept_le18 {n a b : ℕ} (hn : 10^19 ≤ n) (ha : a = n/5) (hab : a+b=n) (j : ℕ) :
    (∑ w ∈ kept n b j, (offset w : ℝ)) ≤ (4:ℝ)^b / 2^18 := by
  obtain ⟨l, k, hb, hk, hu, hs⟩ := lengths hn ha hab
  subst b
  exact clipped (by omega : 0 < n) hk hu hs j

theorem kept_energy {n a b h : ℕ} (hn : 10^19 ≤ n) (ha : a = n/5) (hab : a+b=n)
    (j : ℕ) (hD : (3:ℝ)^(h+1) ≤ (2:ℝ)^b / 2^20) :
    (3:ℝ)^(h+1) * (∑ x, massAt (kept n b j) (pMap a b h) x ^ 2) ≤
      ((1/340) * (2:ℝ)^b)^2 :=
  Split.slice_energy (a := a) (j := j) _ (filter_subset _ _) (kept_le18 hn ha hab j) hD

theorem kept_le {n a b : ℕ} (hn : 10^19 ≤ n) (ha : a = n/5) (hab : a+b=n) (j : ℕ) :
    (∑ w ∈ kept n b j, (offset w : ℝ)) ≤ (4:ℝ)^b / 2^16 :=
  (kept_le18 hn ha hab j).trans (div_le_div_of_nonneg_left (by positivity)
    (by norm_num) (by norm_num))

#print axioms kept_le18
#print axioms kept_le
#print axioms dropped_le

end CollatzDeltaOne.Positive.Windows.Refined.Truncation
end
