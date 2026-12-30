import CollatzReciprocal20.Spine.WordSplit
import CollatzReciprocal20.Spine.Quota

/-!
The quota scan on actual bit strings. The hit test at a pair is
performed before its bits are read. The two singleton orders give the
same next state, but remain distinct words in the cardinality.
-/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 3000000

def quotaPairSize (b c : Fin 2) : Fin 3 := ⟨b.val + c.val, by omega⟩

def quotaFirst (d : ℕ) (w : BWord (2*(d+1))) : Fin 3 :=
  let v : BWord (2*d+1+1) := w
  quotaPairSize (v 0) ((wordTail v) 0)

def quotaRest (d : ℕ) (w : BWord (2*(d+1))) : BWord (2*d) :=
  let v : BWord (2*d+1+1) := w
  wordTail (wordTail v)

/-- State just before pair j. Beyond the last pair keep the terminal state. -/
def quotaState : (d : ℕ) → ℕ × ℕ → BWord (2*d) → ℕ → ℕ × ℕ
  | 0, x, _, _ => x
  | d+1, x, w, 0 => x
  | d+1, x, w, j+1 =>
      quotaState d (pairNext x (quotaFirst d w)) (quotaRest d w) j

def quotaHits (D a : ℕ) : (d : ℕ) → ℕ × ℕ → BWord (2*d) → ℕ
  | 0, _, _ => 0
  | d+1, x, w => middleHit D a x +
      quotaHits D a d (pairNext x (quotaFirst d w)) (quotaRest d w)

theorem quotaHits_prepend (D a d : ℕ) (x : ℕ × ℕ) (b c : Fin 2) (w : BWord (2*d)) :
    quotaHits D a (d+1) x (prefixCons b (prefixCons c w)) =
      middleHit D a x + quotaHits D a d (pairNext x (quotaPairSize b c)) w := by
  simp only [quotaHits, quotaFirst, quotaRest, prefixCons_head, prefixCons_tail]

theorem quotaHits_sum (D a d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) :
    quotaHits D a d x w =
      ∑ j : Fin d, middleHit D a (quotaState d x w j.val) := by
  induction d generalizing x with
  | zero => simp [quotaHits]
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    simp only [quotaHits, Fin.val_zero, Fin.val_succ, quotaState, ih]

theorem quotaHits_eq_card (D a d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) :
    quotaHits D a d x w = ((univ : Finset (Fin d)).filter fun j =>
      middleHit D a (quotaState d x w j.val) = 1).card := by
  rw [quotaHits_sum]
  calc
    _ = ∑ j : Fin d, if middleHit D a (quotaState d x w j.val) = 1
        then (1 : ℕ) else 0 := by
      refine sum_congr rfl ?_
      intro j _
      unfold middleHit
      split_ifs <;> omega
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]

private theorem quota_head_sum (m : ℕ) (f : BWord (m+1) → ℕ) :
    (∑ w, f w) = (∑ u : BWord m, f (prefixCons 0 u)) +
      ∑ u : BWord m, f (prefixCons 1 u) := by
  rw [← (prefixEquiv m).sum_comp f, Fintype.sum_prod_type, Fin.sum_univ_two] <;> rfl

private theorem quota_pair_sum (d : ℕ) (f : BWord (2*(d+1)) → ℕ) :
    (∑ w, f w) =
      ((∑ u : BWord (2*d), f (prefixCons 0 (prefixCons 0 u))) +
        ∑ u : BWord (2*d), f (prefixCons 0 (prefixCons 1 u))) +
      ((∑ u : BWord (2*d), f (prefixCons 1 (prefixCons 0 u))) +
        ∑ u : BWord (2*d), f (prefixCons 1 (prefixCons 1 u))) := by
  refine (quota_head_sum (2*d+1) f).trans ?_
  rw [quota_head_sum (2*d), quota_head_sum (2*d)]

theorem shortfall_eq_sum (D a d M : ℕ) (x : ℕ × ℕ) :
    shortfall D a d M x =
      ∑ w : BWord (2*d), if quotaHits D a d x w < M then 1 else 0 := by
  induction d generalizing M x with
  | zero => cases M <;> simp [shortfall, quotaHits, prefixCard]
  | succ d ih =>
    have child (b c : Fin 2) :
        (∑ w : BWord (2*d), if quotaHits D a (d+1) x (prefixCons b (prefixCons c w)) < M
          then 1 else 0) =
        shortfall D a d (M - middleHit D a x) (pairNext x (quotaPairSize b c)) := by
      rw [ih]
      refine sum_congr rfl ?_
      intro w _
      rw [quotaHits_prepend]
      split_ifs <;> omega
    rw [shortfall, Fin.sum_univ_three, quota_pair_sum, child 0 0, child 0 1, child 1 0, child 1 1]
    simp only [if_neg (by decide : (0 : Fin 3) ≠ 1), if_neg (by decide : (2 : Fin 3) ≠ 1),
      if_pos (show (1 : Fin 3) = 1 from rfl), one_mul,
      show quotaPairSize 0 0 = 0 by rfl, show quotaPairSize 0 1 = 1 by rfl,
      show quotaPairSize 1 0 = 1 by rfl, show quotaPairSize 1 1 = 2 by rfl]
    omega

/-- Exact counting identity for arbitrary starting state and quota. -/
theorem shortfall_eq_card (D a d M : ℕ) (x : ℕ × ℕ) :
    shortfall D a d M x =
      ((univ : Finset (BWord (2*d))).filter fun w => quotaHits D a d x w < M).card := by
  rw [shortfall_eq_sum, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]

theorem shortCount_eq_card (r a M : ℕ) :
    shortCount r a M =
      ((univ : Finset (BWord (2*(9*r/10)))).filter fun w =>
        quotaHits (3 * 3^r) a (9*r/10) (9*r/10,1) w < M).card :=
  shortfall_eq_card (3 * 3^r) a (9*r/10) M (9*r/10,1)

end CollatzRS20
