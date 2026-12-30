import CollatzUniformPrefixBound.Spine.Walk

/-!
The binary words are in forward order. The pair barrier is checked
from the target backwards, so the first i pairs form a suffix.
Four pairs suffice to start a rational lower bound on survival.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single
open Finset CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def suffixOnes {t : ℕ} (w : Word t) (k : ℕ) : ℕ :=
  wt w - ones w (t-k)

def PairSafe {t : ℕ} (w : Word t) : Prop :=
  ∀ i : ℕ, 2*i ≤ t → 20 * suffixOnes w (2*i) ≤ 21*i

theorem suffixOnes_head {t : ℕ} (b : Bool) (w : Word t) {k : ℕ} (hk : k ≤ t) :
    suffixOnes (firstBit t (b,w)) k = suffixOnes w k := by
  unfold suffixOnes
  rw [wt_head, show t+1-k = t-k+1 by omega, ones_head]
  omega

theorem pairSafe_tail {t : ℕ} (b : Bool) (w : Word t)
    (h : PairSafe (firstBit t (b,w))) : PairSafe w := by
  intro i hi
  rw [← suffixOnes_head b w hi]
  exact h i (by omega)

theorem pairSafe_cons {n : ℕ} (a b : Bool) (w : Word (2*n)) :
    PairSafe (pairCons a b w) ↔
      PairSafe w ∧ 20 * (a.toNat + b.toNat + wt w) ≤ 21*(n+1) := by
  have he : suffixOnes (pairCons a b w) (2*(n+1)) = a.toNat + b.toNat + wt w := by
    rw [suffixOnes, Nat.mul_succ, Nat.sub_self, ones_zero, Nat.sub_zero, wt_pairCons]
  constructor
  · intro h
    refine ⟨pairSafe_tail b w (pairSafe_tail a (firstBit _ (b,w)) h), ?_⟩
    rw [← he]
    exact h (n+1) (by omega)
  · rintro ⟨hw,ht⟩ i hi
    by_cases h : i = n+1
    · rw [h,he]
      exact ht
    · have h' : 2*i ≤ 2*n := by omega
      rw [pairCons, suffixOnes_head a _ (by omega : 2*i ≤ 2*n+1), suffixOnes_head b w h']
      exact hw i h'

namespace PairCount

private def total (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ w : Word (2*n), if PairSafe w then f (wt w) else 0

private def marked (n : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  if 20*h ≤ 21*n then f h else 0

private def advance (n : ℕ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  marked n f h + marked n f (1+h) + marked n f (1+h) + marked n f (2+h)

private theorem advance_total (n : ℕ) (f : ℕ → ℝ) :
    total (n+1) f = total n (advance (n+1) f) := by
  unfold total
  rw [Nat.mul_succ, sum_pairs]
  refine sum_congr rfl ?_
  intro w _
  by_cases hw : PairSafe w
  · simp only [pairSafe_cons, hw, true_and, wt_pairCons, if_true,
      Bool.toNat_false, Bool.toNat_true, Nat.zero_add, Nat.add_zero, advance, marked]
  · simp only [pairSafe_cons, hw, false_and, if_false, add_zero]

private theorem initial (f : ℕ → ℝ) : total 0 f = f 0 := by
  have he (w : Word 0) : PairSafe w := by
    intro i hi
    have hi0 : i = 0 := by omega
    simp [hi0, suffixOnes, wt]
  simp [total, he, wt, Word, Fintype.card_fun]

private theorem one (f : ℕ → ℝ) : total 1 f = f 0 + 2*f 1 := by
  rw [advance_total 0, initial]
  norm_num [advance, marked] <;> ring

private theorem two (f : ℕ → ℝ) : total 2 f = f 0 + 4*f 1 + 5*f 2 := by
  rw [advance_total 1, one]
  norm_num [advance, marked] <;> ring

private theorem three (f : ℕ → ℝ) : total 3 f = f 0 + 6*f 1 + 14*f 2 + 14*f 3 := by
  rw [advance_total 2, two]
  norm_num [advance, marked] <;> ring

private theorem four (f : ℕ → ℝ) :
    total 4 f = f 0 + 8*f 1 + 27*f 2 + 48*f 3 + 42*f 4 := by
  rw [advance_total 3, three]
  norm_num [advance, marked] <;> ring

/-- This potential has mean equal to its current value after one fair pair. -/
private def risk (n h : ℕ) : ℝ := (6/5:ℝ)^h * (100/121:ℝ)^n

private def credit (n h : ℕ) : ℝ := 1 - risk n h

private theorem outside {n h : ℕ} (he : ¬ 20*h ≤ 21*n) : 1 ≤ risk n h := by
  have hl : 1 ≤ risk n h ^ 20 := by
    calc
      (1:ℝ) ≤ ((6/5:ℝ)^21 * (100/121:ℝ)^20)^n :=
        one_le_pow₀ (by norm_num)
      _ = (6/5:ℝ)^(21*n) * (100/121:ℝ)^(n*20) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 20 n]
      _ ≤ (6/5:ℝ)^(h*20) * (100/121:ℝ)^(n*20) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity)
      _ = risk n h ^ 20 := by rw [risk, mul_pow, ← pow_mul, ← pow_mul]
  by_contra! hlt
  have hu : risk n h ^ 20 ≤ risk n h ^ 1 :=
    pow_le_pow_of_le_one (by unfold risk; positivity) hlt.le (by decide)
  rw [pow_one] at hu
  exact (not_lt_of_ge hl) (hu.trans_lt hlt)

private theorem keep (n h : ℕ) : credit n h ≤ marked n (credit n) h := by
  unfold marked
  split
  · exact le_rfl
  · rename_i he
    exact sub_nonpos.mpr (outside he)

private theorem fair (n h : ℕ) : 4 * credit n h ≤ advance (n+1) (credit (n+1)) h := by
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add (keep (n+1) h)
    (keep (n+1) (1+h))) (keep (n+1) (1+h))) (keep (n+1) (2+h)))
  unfold credit risk
  rw [pow_succ, pow_add _ 1 h, pow_add _ 2 h]
  exact le_of_eq (by ring)

private theorem grow (n : ℕ) : 4 * total n (credit n) ≤ total (n+1) (credit (n+1)) := by
  rw [advance_total]
  unfold total
  rw [mul_sum]
  refine sum_le_sum ?_
  intro w _
  by_cases hw : PairSafe w
  · simp only [if_pos hw]
    exact fair n _
  · simp only [if_neg hw, mul_zero, le_refl]

private theorem after_four (n : ℕ) (hn : 4 ≤ n) :
    (92/1000:ℝ) * 4^n ≤ total n (credit n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [four]
    norm_num [credit, risk]
  | succ n _ ih =>
    refine le_trans ?_ (grow n)
    rw [pow_succ, ← mul_assoc, mul_comm _ (4:ℝ)]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

private theorem bound (n : ℕ) : (92/1000:ℝ) * 4^n ≤ total n (fun _ => 1) := by
  by_cases h : 4 ≤ n
  · refine (after_four n h).trans ?_
    unfold total
    refine sum_le_sum ?_
    intro w _
    by_cases hw : PairSafe w
    · simp only [if_pos hw, credit]
      exact sub_le_self _ (by unfold risk; positivity)
    · simp only [if_neg hw, le_refl]
  · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [initial]
      norm_num
    · rw [one]
      norm_num
    · rw [two]
      norm_num
    · rw [three]
      norm_num

end PairCount

theorem pair_survival (n : ℕ) :
    (92/1000:ℝ) * 4^n ≤
      ((univ.filter fun w : Word (2*n) => PairSafe w).card : ℝ) := by
  have h := PairCount.bound n
  unfold PairCount.total at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact h

end CollatzDeltaOne.Positive.Single
end
