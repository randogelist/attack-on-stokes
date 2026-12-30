import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.SurvivalRisk
import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words.Cut.Spine.Coarsen

/-!
Test the rank j congruence at the final horizon, even when the j-th
odd bit has yet to arrive. This payment lies between the completed
and unfinished tests. The first hit of a separate count s partitions
the payment at every intermediate length.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
open Finset Filter Topology CollatzUniformPrefixBound
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def exactPay {n : ℕ} (j y : ℕ) (w : Word n) : ℝ :=
  if PairSafe w ∧ OnClass j y w then (3:ℝ)^j / 2^n else 0

def exactMass (j y n : ℕ) : ℝ := ∑ w : Word n, exactPay j y w

private theorem payment_bounds {n : ℕ} (j y : ℕ) (w : Word n) :
    completedPay j j y w ≤ exactPay j y w ∧ exactPay j y w ≤ pay j y w := by
  by_cases h : PairSafe w ∧ OnClass j y w
  · have hp : Pass j y w := ⟨h.1,fun _ => h.2⟩
    rw [completedPay,exactPay,if_pos h,pay,if_pos hp]
    refine ⟨?_,le_rfl⟩
    split
    · exact le_rfl
    · positivity
  · rw [exactPay,if_neg h]
    constructor
    · unfold completedPay
      split
      · rename_i hw
        have hn : ¬Pass j y w := fun hh => h ⟨hh.1,hh.2 hw⟩
        exact le_of_eq (by rw [pay,if_neg hn])
      · exact le_rfl
    · unfold pay
      split <;> positivity

theorem exact_limit (j y : ℕ) :
    Tendsto (exactMass j y) atTop (𝓝 (stopped y j)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (completed_limit (le_refl j) y) (finite_limit j y) ?_ ?_
  · intro n
    unfold completedMass exactMass
    exact sum_le_sum fun w _ => (payment_bounds j y w).1
  · intro n
    unfold exactMass finiteMass
    exact sum_le_sum fun w _ => (payment_bounds j y w).2

/-- Extend an inverse prefix by k arbitrary bits before testing the payment. -/
def grow (j y : ℕ) : ℕ → {ℓ : ℕ} → Word ℓ → ℝ
  | 0, _, w => exactPay j y w
  | k+1, ℓ, w => grow j y k (firstBit ℓ (false,w)) +
      grow j y k (firstBit ℓ (true,w))

theorem grow_nonneg {ℓ : ℕ} (j y k : ℕ) (w : Word ℓ) :
    0 ≤ grow j y k w := by
  induction k generalizing ℓ with
  | zero => rw [grow,exactPay]; split <;> positivity
  | succ k ih => rw [grow]; exact add_nonneg (ih _) (ih _)

theorem grow_total (j y k ℓ : ℕ) :
    (∑ w : Word ℓ, grow j y k w) = exactMass j y (ℓ+k) := by
  induction k generalizing ℓ with
  | zero => simp only [grow,exactMass,Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ,← Nat.succ_add,← ih (ℓ+1),CollatzUniformPrefixBound.sum_cons]
    exact sum_congr rfl fun w _ => by rw [grow]

def boundary (s j y N ℓ : ℕ) : ℝ :=
  ∑ w : Word ℓ, if wt w < s then grow j y (N-ℓ) w else 0

def newly (s j y N ℓ : ℕ) : ℝ :=
  ∑ w : Word ℓ, if firstHit s w then grow j y (N-ℓ) w else 0

theorem newly_nonneg (s j y N ℓ : ℕ) : 0 ≤ newly s j y N ℓ := by
  unfold newly
  refine sum_nonneg fun w _ => ?_
  split
  · exact grow_nonneg _ _ _ _
  · exact le_rfl

theorem boundary_nonneg (s j y N ℓ : ℕ) : 0 ≤ boundary s j y N ℓ := by
  unfold boundary
  refine sum_nonneg fun w _ => ?_
  split
  · exact grow_nonneg _ _ _ _
  · exact le_rfl

theorem boundary_zero {s : ℕ} (hs : 0 < s) (j y N : ℕ) :
    boundary s j y N 0 = exactMass j y N := by
  calc
    _ = ∑ w : Word 0, grow j y N w := by
      unfold boundary
      rw [Nat.sub_zero]
      exact sum_congr rfl fun w _ => if_pos (show wt w < s by simpa [wt] using hs)
    _ = _ := by rw [grow_total,Nat.zero_add]

private theorem split_hit {ℓ : ℕ} (s : ℕ) (w : Word ℓ) (b : Bool) (x : ℝ) :
    (if wt w < s then x else 0) =
      (if firstHit s (firstBit ℓ (b,w)) then x else 0) +
      (if wt (firstBit ℓ (b,w)) < s then x else 0) := by
  simp only [firstHit,Equiv.symm_apply_apply,wt_head]
  cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;>
    split_ifs <;> first | omega | ring

theorem boundary_step {ℓ N : ℕ} (s j y : ℕ) (hℓ : ℓ < N) :
    boundary s j y N ℓ = newly s j y N (ℓ+1) + boundary s j y N (ℓ+1) := by
  unfold boundary newly
  rw [CollatzUniformPrefixBound.sum_cons,CollatzUniformPrefixBound.sum_cons,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  rw [show N-ℓ = N-(ℓ+1)+1 by omega,grow]
  have h₀ := split_hit s w false (grow j y (N-(ℓ+1)) (firstBit ℓ (false,w)))
  have h₁ := split_hit s w true (grow j y (N-(ℓ+1)) (firstBit ℓ (true,w)))
  rw [add_add_add_comm,← h₀,← h₁]
  by_cases h : wt w < s <;> simp [h]

theorem boundary_sum {L U N : ℕ} (hL : L ≤ U) (hU : U ≤ N) (s j y : ℕ) :
    (∑ ℓ ∈ Finset.Ioc L U, newly s j y N ℓ) = boundary s j y N L - boundary s j y N U := by
  revert hU
  induction U, hL using Nat.le_induction with
  | base => intro _; simp
  | succ U hL ih =>
    intro hU
    have hu : Finset.Ioc L (U+1) = insert (U+1) (Finset.Ioc L U) := by
      ext k
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    have hn : U+1 ∉ Finset.Ioc L U := by simp
    rw [hu,sum_insert hn,ih (by omega)]
    linarith only [boundary_step s j y (show U < N from hU)]

#print axioms exact_limit
#print axioms boundary_zero
#print axioms boundary_sum
end CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Words
end
