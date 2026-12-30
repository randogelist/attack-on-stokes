import CollatzReciprocal20.Spine.Core

/-!
The remaining estimate can be stated as an inequality of natural numbers
with no optimization over endpoint predicates. The finite support is
formed just from the observed pairs. Each excess uses truncated subtraction.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace CollatzRS20
open Finset CollatzAP

def entry (t i : ℕ) : ℕ × ℕ := (oddCount t (i+1), tag t (i+1))
def supportAt (t : ℕ) := (range (period t)).image (entry t)

def fullCount (t : ℕ) (u : ℕ × ℕ) :=
  ((range (period t)).filter fun i => entry t i = u).card

def restrictedCount (t : ℕ) (u : ℕ × ℕ) :=
  (((range (period t)).filter fun i => entry t i = u).filter
    fun i => (i+1) % 3 = 2).card

def excess (t : ℕ) (u : ℕ × ℕ) :=
  3 * restrictedCount t u - fullCount t u

def discrepancy (t : ℕ) := ∑ u ∈ supportAt t, excess t u

/-- Single finite comparison per scale. The eventual quantifier is essential. -/
def HistogramBound : Prop :=
  ∃ J : ℕ, ∀ j ≥ J, precision j * discrepancy (depth j) ≤ 2 ^ depth j

/-- One exponent in the fixed-length estimate suffices. -/
def FixedLengthMixing : Prop :=
  ∃ C T : ℕ, ∀ t ≥ T, t ^ 100011 * discrepancy t ≤ C * 2^t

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
    exact ⟨fun hi => (mem_filter.mp hi).1, fun hi => mem_filter.mpr ⟨hi, trivial⟩⟩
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

theorem finite_test {t D : ℕ} (h : D * discrepancy t ≤ 2 ^ t) :
    LiftTest t D := by
  intro L W hw
  have he : 3 * testSum t classTwo W ≤ testSum t allStarts W + L * discrepancy t := by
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
  calc
    _ = D * (3 * testSum t classTwo W) := by ring
    _ ≤ D * (testSum t allStarts W + L * discrepancy t) := Nat.mul_le_mul_left _ he
    _ = D * testSum t allStarts W + L * (D * discrepancy t) := by ring
    _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ h)

theorem lifts_of_histogram (h : HistogramBound) : DyadicLifts := by
  obtain ⟨J,hJ⟩ := h
  exact ⟨J, fun j hj => finite_test (hJ j hj)⟩


/-- The indicator of cells with a positive excess attains the discrepancy. -/
theorem finite_test_iff (t D : ℕ) :
    LiftTest t D ↔ D * discrepancy t ≤ 2^t := by
  refine ⟨?_,finite_test⟩
  intro hh
  let W : ℕ → ℕ → ℕ := fun h v =>
    if fullCount t (h,v) < 3 * restrictedCount t (h,v) then 1 else 0
  have hw (h v : ℕ) : W h v ≤ 1 := by
    dsimp only [W]
    split <;> decide
  have he : 3 * testSum t classTwo W = testSum t allStarts W + discrepancy t := by
    rw [group_two,group_full,discrepancy,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨h,v⟩ _
    dsimp only [W,excess]
    split <;> simp only [mul_zero,mul_one] <;> omega
  have hb := hh 1 W hw
  rw [mul_comm 3 D,mul_assoc,he,mul_add,one_mul] at hb
  exact Nat.le_of_add_le_add_left hb

theorem dyadic_lifts_iff : DyadicLifts ↔ HistogramBound := by
  refine ⟨?_, lifts_of_histogram⟩
  rintro ⟨J,hJ⟩
  exact ⟨J, fun j hj => (finite_test_iff _ _).mp (hJ j hj)⟩


private theorem total_in_class (n : ℕ) :
    (∑ i ∈ range (3*n), if classTwo (i+1) then (1:ℕ) else 0) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have h₀ : ¬ classTwo (3*n+0+1) := by unfold classTwo; omega
    have h₁ : classTwo (3*n+1+1) := by unfold classTwo; omega
    have h₂ : ¬ classTwo (3*n+2+1) := by unfold classTwo; omega
    rw [sum_range_succ, sum_range_succ, sum_range_succ,
        if_neg h₂, if_pos h₁, if_neg h₀]
    simp

theorem full_total (t : ℕ) :
    (∑ u ∈ supportAt t, fullCount t u) = 3 * 2^t := by
  have he := group_full t (fun _ _ => 1)
  simp only [mul_one] at he
  rw [← he]
  simp [testSum,allStarts,period]

theorem restricted_total (t : ℕ) :
    (∑ u ∈ supportAt t, restrictedCount t u) = 2^t := by
  have he := group_two t (fun _ _ => 1)
  simp only [mul_one] at he
  rw [← he]
  exact total_in_class (2^t)

/-- The absolute sum before dividing by the size of the full period.
Each summand is the sum of the two opposite truncated differences. -/
def absoluteSum (t : ℕ) :=
  ∑ u ∈ supportAt t, (excess t u + (fullCount t u - 3 * restrictedCount t u))

theorem absoluteSum_eq (t : ℕ) : absoluteSum t = 2 * discrepancy t := by
  have he :
      absoluteSum t + 3 * (∑ u ∈ supportAt t, restrictedCount t u) =
      2 * discrepancy t + ∑ u ∈ supportAt t, fullCount t u := by
    unfold absoluteSum discrepancy
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro u _
    unfold excess
    omega
  rw [full_total,restricted_total] at he
  exact Nat.add_right_cancel he

/-- Integer version of the required single exponent in (28).
The observable is computed on a full period, grouped by (h,v). -/
def PeriodMixing : Prop :=
  ∃ C T : ℕ, ∀ t ≥ T, t ^ 100011 * absoluteSum t ≤ C * period t

theorem fixed_of_period (h : PeriodMixing) : FixedLengthMixing := by
  obtain ⟨C,T,hCT⟩ := h
  refine ⟨C*3,T,?_⟩
  intro t ht
  have hb := hCT t ht
  rw [absoluteSum_eq,period,← mul_assoc C] at hb
  exact (Nat.mul_le_mul_left _ (show discrepancy t ≤ 2 * discrepancy t by omega)).trans hb

end CollatzRS20
