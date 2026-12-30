import CollatzReciprocal20.Spine.QuotaWords

/-!
States of the quota scan in terms of actual prefix counts. Indices run
from zero through d for the states and from zero through d-1 for pairs.
The hit at index j depends only on the first 2*j bits.
-/

namespace CollatzRS20
open Finset
set_option maxHeartbeats 3000000

/-- Count the ones in pair j. The extension beyond the word is zero. -/
def quotaPairAt : (d : ℕ) → BWord (2*d) → ℕ → Fin 3
  | 0, _, _ => 0
  | d+1, w, 0 => quotaFirst d w
  | d+1, w, j+1 => quotaPairAt d (quotaRest d w) j

theorem quotaPairAt_bits (d : ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j < d) :
    quotaPairAt d w j = quotaPairSize (w ⟨2*j, by omega⟩) (w ⟨2*j+1, by omega⟩) := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (w := quotaRest d w) (j := j) (by omega)

theorem quotaState_zero (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) :
    quotaState d x w 0 = x := by cases d <;> rfl

theorem quotaState_step (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j < d) :
    quotaState d x w (j+1) = pairNext (quotaState d x w j) (quotaPairAt d w j) := by
  induction d generalizing x j with
  | zero => omega
  | succ d ih =>
    cases j with
    | zero => exact quotaState_zero d (pairNext x (quotaFirst d w)) (quotaRest d w)
    | succ j =>
      simp only [quotaState, quotaPairAt]
      apply ih
      omega

/-- This includes the transition to the terminal state when j is the last pair. -/
theorem quotaState_succ (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) (j : Fin d) :
    quotaState d x w (j.val+1) = pairNext (quotaState d x w j.val) (quotaPairAt d w j.val) :=
  quotaState_step d x w j.val j.isLt

def quotaOnes (d : ℕ) (w : BWord (2*d)) (j : ℕ) : ℕ :=
  ∑ k ∈ range j, (quotaPairAt d w k).val

theorem quotaOnes_succ (d : ℕ) (w : BWord (2*d)) (j : ℕ) :
    quotaOnes d w (j+1) = quotaOnes d w j + (quotaPairAt d w j).val := by
  unfold quotaOnes
  rw [sum_range_succ]

theorem quotaState_formula (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j ≤ d) :
    quotaState d x w j = (x.1 - j, x.2 * 3^(quotaOnes d w j)) := by
  induction j with
  | zero => simp [quotaState_zero, quotaOnes]
  | succ j ih =>
    rw [quotaState_step d x w j (by omega), ih (by omega), quotaOnes_succ]
    simp only [pairNext, Nat.sub_sub, pow_add, Nat.mul_assoc]

/-- Initial segment containing exactly j complete pairs. -/
def quotaPrefix (d : ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j ≤ d) : BWord (2*j) :=
  fun i => w ⟨i.val, by omega⟩

private theorem quota_word_pair (d : ℕ) (w : BWord (2*(d+1))) :
    wordOnes w = wordOnes (quotaRest d w) + (quotaFirst d w).val := by
  let v : BWord (2*d+1+1) := w
  change wordOnes v = wordOnes (wordTail (wordTail v)) +
    ((v 0).val + ((wordTail v) 0).val)
  rw [wordOnes, wordOnes]
  omega

theorem quotaOnes_eq_word (d : ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j ≤ d) :
    quotaOnes d w j = wordOnes (quotaPrefix d w j hj) := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [quotaOnes, sum_range_zero] <;> rfl
  | succ d ih =>
    cases j with
    | zero => rw [quotaOnes, sum_range_zero] <;> rfl
    | succ j =>
      have hh := ih (w := quotaRest d w) (j := j) (by omega)
      unfold quotaOnes at hh ⊢
      rw [sum_range_succ', quota_word_pair]
      simp only [quotaPairAt]
      rw [hh] <;> first | rfl | exact Nat.add_comm _ _

/-- The state uses only the count in the prefix ending just before pair j. -/
theorem quotaState_prefix (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) (j : ℕ) (hj : j ≤ d) :
    quotaState d x w j = (x.1 - j, x.2 * 3^(wordOnes (quotaPrefix d w j hj))) := by
  rw [quotaState_formula d x w j hj, quotaOnes_eq_word d w j hj]

theorem quotaState_terminal (d : ℕ) (x : ℕ × ℕ) (w : BWord (2*d)) :
    quotaState d x w d = (x.1 - d, x.2 * 3^(wordOnes w)) := by
  have he : quotaPrefix d w d le_rfl = w := by funext i; rfl
  rw [quotaState_prefix d x w d le_rfl, he]

end CollatzRS20
