import CollatzReciprocalSummability20Bridge

/-! The minimum below is taken over the forward orbit of the given start.
An orbit includes its starting value at time zero. -/
namespace CollatzUniformPrefixBound.Moments
open ConditionalClosure ConditionalClosure.Reciprocal20
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem has_value (n : ℕ) : ∃ v : ℕ, ∃ k : ℕ, CollatzAP.orbit k n = v :=
  ⟨n,0,rfl⟩

def minimum (n : ℕ) : ℕ := Nat.find (has_value n)

theorem minimum_attained (n : ℕ) : ∃ k : ℕ, CollatzAP.orbit k n = minimum n :=
  Nat.find_spec (has_value n)

theorem minimum_le (n k : ℕ) : minimum n ≤ CollatzAP.orbit k n :=
  Nat.find_min' (has_value n) ⟨k,rfl⟩

theorem minimum_le_self (n : ℕ) : minimum n ≤ n := minimum_le n 0

theorem tail_iff {n : ℕ} (hn : 0 < n) (Y : ℕ) :
    OrbitTail Y n ↔ Y < minimum n := by
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := minimum_attained n
    exact (ht.2 k).trans_eq hk
  · intro hm
    exact ⟨hn, fun k => hm.trans_le (minimum_le n k)⟩

def tailMoment (s : ℝ) (Y X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, if OrbitTail Y n then (minimum n : ℝ) ^ s else 0

theorem tail_empty (s : ℝ) {Y X : ℕ} (h : X ≤ Y) : tailMoment s Y X = 0 := by
  unfold tailMoment
  refine Finset.sum_eq_zero ?_
  intro n hn
  have hnX := (Finset.mem_Icc.mp hn).2
  exact if_neg fun ht => (not_lt_of_ge (hnX.trans h)) (ht.2 0)

/-- The band Y < minimum ≤ 2Y costs at most (2Y)^s per start in the tail. -/
theorem split_tail {s : ℝ} (hs : 0 ≤ s) (Y X : ℕ) :
    tailMoment s Y X ≤ tailMoment s (2*Y) X +
      (prefixCount (OrbitTail Y) X : ℝ) * ((↑(2*Y) : ℝ) ^ s) := by
  have he : (∑ n ∈ Finset.Icc 1 X,
      if OrbitTail Y n then (↑(2*Y) : ℝ) ^ s else 0) =
      (prefixCount (OrbitTail Y) X : ℝ) * ((↑(2*Y) : ℝ) ^ s) := by
    unfold prefixCount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [← he]
  unfold tailMoment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro n hn
  have hp : 0 < n := (Finset.mem_Icc.mp hn).1
  by_cases h : OrbitTail Y n
  · by_cases hh : OrbitTail (2*Y) n
    · simp only [if_pos h, if_pos hh]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hle : minimum n ≤ 2*Y :=
        le_of_not_gt (fun hm => hh ((tail_iff hp _).mpr hm))
      simp only [if_pos h, if_neg hh, zero_add]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) hs
  · have hh : ¬ OrbitTail (2*Y) n := by
      intro ht
      exact h ⟨hp,fun k => lt_of_le_of_lt (by omega : Y ≤ 2*Y) (ht.2 k)⟩
    simp [h,hh]

theorem full_le {s : ℝ} (hs : 0 ≤ s) (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (minimum n : ℝ) ^ s) ≤ (X : ℝ) + tailMoment s 1 X := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 X,
        ((1 : ℝ) + if OrbitTail 1 n then (minimum n : ℝ) ^ s else 0) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      by_cases h : OrbitTail 1 n
      · rw [if_pos h]
        exact le_add_of_nonneg_left zero_le_one
      · have hp : 0 < n := (Finset.mem_Icc.mp hn).1
        have hle : minimum n ≤ 1 :=
          le_of_not_gt (fun hm => h ((tail_iff hp _).mpr hm))
        have hu : (minimum n : ℝ) ≤ 1 := by exact_mod_cast hle
        rw [if_neg h, add_zero]
        exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hs).trans_eq (Real.one_rpow _)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp only [tailMoment, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
        Nat.add_sub_cancel]

end
end CollatzUniformPrefixBound.Moments
