import CollatzDeltaOne.StrongestBound.Spine.Windows

/-!
The unit classes need not have nested successful route sets.
Only the marginal failure bounds at each budget are used.
-/
namespace CollatzDeltaOne.StrongestBound
open Finset
variable {ι : Type*}

/-- score is the largest discount available on a class, or zero. The
last discount is zero and serves only as an integration endpoint. -/
theorem adaptiveFailure (I : Finset ι) (w score : ι → ℝ)
    (n : ℕ) (discount fail : ℕ → ℝ)
    (works : ℕ → ι → Prop) [∀ i j, Decidable (works i j)]
    (hw : ∀ j ∈ I, 0 ≤ w j) (hm : ∑ j ∈ I, w j = 1)
    (hs : ∀ j ∈ I, 0 ≤ score j)
    (hstart : discount 0 = 1) (hend : discount n = 0)
    (hd : ∀ i < n, discount (i+1) ≤ discount i)
    (ha : ∀ i < n, ∀ j ∈ I, works i j → discount i ≤ score j)
    (hf : ∀ i < n, (∑ j ∈ I, if works i j then 0 else w j) ≤ fail i) :
    (∑ j ∈ I, w j * (1 - score j)) ≤
      ∑ i ∈ range n, (discount i - discount (i+1)) * fail i := by
  let X := fun i => 1 - discount i
  have he : ∀ j ∈ I, 1 - score j ≤ X n := by
    intro j hj
    dsimp [X]
    rw [hend]
    exact sub_le_sub_left (hs j hj) 1
  have hmono : ∀ i < n, X i ≤ X (i+1) :=
    fun i hi => sub_le_sub_left (hd i hi) 1
  have htail : ∀ i < n, liftTail I w (fun j => 1 - score j) (X i) ≤ fail i := by
    intro i hi
    refine le_trans ?_ (hf i hi)
    unfold liftTail
    refine sum_le_sum fun j hj => ?_
    by_cases h : works i j
    · have hnot : ¬ X i < 1 - score j :=
        not_lt.mpr (sub_le_sub_left (ha i hi j hj h) 1)
      simp [h, hnot]
    · rw [if_neg h]
      split
      · exact le_rfl
      · exact hw j hj
  apply (lift_ladder_bound I w (fun j => 1 - score j) n X fail hw hm he hmono htail).trans
  have h0 : X 0 = 0 := by simp [X, hstart]
  rw [h0, zero_add]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  dsimp [X]
  ring

end CollatzDeltaOne.StrongestBound
