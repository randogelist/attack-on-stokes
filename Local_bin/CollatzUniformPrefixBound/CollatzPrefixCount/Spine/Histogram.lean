import CollatzPrefixCount.Spine.Periods

/-!
The remaining estimate can be stated as an inequality of natural numbers
with no optimization over endpoint predicates. The finite support is
formed just from the observed pairs. Each excess uses truncated subtraction.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

noncomputable section
namespace ConditionalClosure.Reciprocal20.Periods
open Finset CollatzAP

def entry (t i : ℕ) : ℕ × ℕ := (recordOdds t (i+1), tag t (i+1))
def supportAt (t : ℕ) := (range (period t)).image (entry t)

def fullCount (t : ℕ) (u : ℕ × ℕ) :=
  ((range (period t)).filter fun i => entry t i = u).card

def restrictedCount (t : ℕ) (u : ℕ × ℕ) :=
  (((range (period t)).filter fun i => entry t i = u).filter
    fun i => (i+1) % 3 = 2).card

def excess (t : ℕ) (u : ℕ × ℕ) :=
  3 * restrictedCount t u - fullCount t u

def discrepancy (t : ℕ) := ∑ u ∈ supportAt t, excess t u


/-- One complete period per dyadic length. The same constant must work
at every scale, though it can absorb any finite initial segment. -/
def DyadicHistogram (m : ℕ) : Prop :=
  ∃ L : ℕ, ∀ j : ℕ, (2^j)^m * discrepancy (2^j) ≤ L * 2^(2^j)

open scoped Classical

private theorem group_sum (t : ℕ) (p : ℕ → Prop) (W : ℕ → ℕ → ℕ) :
    testSum t p W =
      ∑ u ∈ supportAt t,
        (((range (period t)).filter fun i => entry t i = u).filter
          fun i => p (i+1)).card * W u.1 u.2 := by
  let f (i : ℕ) := if p (i+1) then W (entry t i).1 (entry t i).2 else 0
  have split (u : ℕ × ℕ) :
      (((range (period t)).filter fun i => entry t i = u).filter
          fun i => p (i+1)).card * W u.1 u.2 =
      ∑ i ∈ range (period t), if entry t i = u then f i else 0 := by
    rw [← sum_filter]
    let s := (range (period t)).filter fun i => entry t i = u
    calc
      _ = ∑ _i ∈ s.filter (fun i => p (i+1)), W u.1 u.2 := by
        rw [sum_const, nsmul_eq_mul, Nat.cast_id] <;> rfl
      _ = ∑ i ∈ s, f i := by
        rw [sum_filter]
        refine sum_congr rfl ?_
        intro i hi
        unfold f
        rw [(mem_filter.mp hi).2]
  symm
  calc
    _ = ∑ u ∈ supportAt t, ∑ i ∈ range (period t),
          if entry t i = u then f i else 0 := sum_congr rfl (fun u _ => split u)
    _ = ∑ i ∈ range (period t), f i := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i hi
      have hm : entry t i ∈ supportAt t := mem_image_of_mem (entry t) hi
      simp [hm]
    _ = _ := rfl

private theorem group_full (t : ℕ) (W : ℕ → ℕ → ℕ) :
    testSum t allStarts W =
      ∑ u ∈ supportAt t, fullCount t u * W u.1 u.2 := by
  rw [group_sum]
  refine sum_congr rfl ?_
  intro u _
  have he : (((range (period t)).filter fun i => entry t i = u).filter
      fun i => allStarts (i+1)) = ((range (period t)).filter fun i => entry t i = u) := by
    ext i
    constructor
    · intro hi
      exact (mem_filter.mp hi).1
    · intro hi
      exact mem_filter.mpr ⟨hi, trivial⟩
  rw [he] <;> rfl

private theorem group_two (t : ℕ) (W : ℕ → ℕ → ℕ) :
    testSum t classTwo W =
      ∑ u ∈ supportAt t, restrictedCount t u * W u.1 u.2 := by
  rw [group_sum]
  refine sum_congr rfl ?_
  intro u _
  have he : (((range (period t)).filter fun i => entry t i = u).filter
      fun i => classTwo (i+1)) = (((range (period t)).filter fun i => entry t i = u).filter
      fun i => (i+1) % 3 = 2) := by
    ext i
    constructor
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
    · intro hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  rw [he] <;> rfl

theorem test_discrepancy (t L : ℕ) (W : ℕ → ℕ → ℕ) (hw : ∀ h v, W h v ≤ L) :
    3 * testSum t classTwo W ≤ testSum t allStarts W + L * discrepancy t := by
  rw [group_two,group_full,discrepancy,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro u _
  have ht : 3 * restrictedCount t u ≤ fullCount t u + excess t u := by
    unfold excess
    omega
  calc
    _ = (3 * restrictedCount t u) * W u.1 u.2 := (mul_assoc _ _ _).symm
    _ ≤ (fullCount t u + excess t u) * W u.1 u.2 := Nat.mul_le_mul_right _ ht
    _ ≤ _ := by
      rw [add_mul, mul_comm (excess t u)]
      exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (hw _ _))

end ConditionalClosure.Reciprocal20.Periods
end
