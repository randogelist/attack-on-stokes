import CollatzMonks.R4.Spine.Branch

namespace CollatzMonks.R4

lemma bracket {D N : ℕ} (h : D ≤ N) (hd : 0 < D) :
    ∃ r : ℕ, D*22^r ≤ N ∧ N < D*22^r*22 := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h0 : D ≤ n
    · obtain ⟨r, hr, hu⟩ := ih h0
      by_cases ht : n+1 < D*22^r*22
      · exact ⟨r, by omega, ht⟩
      · refine ⟨r+1, ?_⟩
        rw [pow_succ, ← Nat.mul_assoc]
        omega
    · refine ⟨0, ?_⟩
      simp only [pow_zero, mul_one]
      omega

theorem failure_growth (h : ¬ Collatz) :
    ∃ D : ℕ, 0 < D ∧ ∀ N T : ℕ, D ≤ N →
      N^2 < (D*22)^2 * (B T N)^9 := by
  obtain ⟨i,hi⟩ := seed h
  refine ⟨i+1, Nat.succ_pos _, ?_⟩
  intro N T hn
  obtain ⟨r,hr,hu⟩ := bracket hn (Nat.succ_pos _)
  obtain ⟨S,hc,hs⟩ := generation i hi r
  have hb : 2^r ≤ B T N := by
    rw [← hc]
    exact count_failed T N S (fun j hj =>
      ⟨bad_ap (hs j hj).1, lt_of_lt_of_le (hs j hj).2 hr⟩)
  have he : (22^r : ℕ)^2 ≤ (2^r)^9 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm r 2, Nat.mul_comm r 9, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num : (22:ℕ)^2 ≤ 2^9) r
  calc
    N^2 < ((i+1)*22^r*22)^2 := by
      rw [sq,sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left N hu.le)
        (Nat.mul_lt_mul_of_pos_right hu (by omega))
    _ = ((i+1)*22)^2 * (22^r)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (he.trans (Nat.pow_le_pow_left hb 9))

/-- Each individual success certificate uses only a finite deadline. -/
def Sparse : Prop :=
  ∀ k L : ℕ, ∃ N T : ℕ, L ≤ N ∧ k * (B T N)^9 < N^2

theorem of_sparse (hs : Sparse) : Collatz := by
  by_contra h
  obtain ⟨D,_,hd⟩ := failure_growth h
  obtain ⟨N,T,hn,hu⟩ := hs ((D*22)^2) D
  exact (hd N T hn).not_ge hu.le

lemma zero_deadline (h : Collatz) (N : ℕ) :
    ∃ t : ℕ, ∀ T ≥ t, B T N = 0 := by
  induction N with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨u,hu⟩ := h (P n) (by unfold P; omega)
    refine ⟨t+u, ?_⟩
    intro T hT
    have hh : (List.range (T+1)).any (fun j => decide (C^[j] (P n) = 1)) = true :=
      List.any_eq_true.mpr ⟨u, List.mem_range.mpr (by omega), decide_eq_true hu⟩
    have hm : missed T n = false := by unfold missed; rw [hh] <;> rfl
    change B T n + (if missed T n then 1 else 0) = 0
    simp [hm,ht T (by omega)]

theorem sparse_iff : Sparse ↔ Collatz := by
  refine ⟨of_sparse, ?_⟩
  intro h k L
  obtain ⟨t,ht⟩ := zero_deadline h (L+1)
  refine ⟨L+1,t,by omega,?_⟩
  rw [ht t le_rfl]
  simp only [zero_pow (by decide : (9:ℕ) ≠ 0), mul_zero]
  positivity

end CollatzMonks.R4
