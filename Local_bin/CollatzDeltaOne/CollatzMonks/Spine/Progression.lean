import CollatzMonks.Spine.Definitions

namespace CollatzMonks

lemma back {n : ℕ} (h : Hit (C n)) : Hit n := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t+1, by rw [Function.iterate_succ_apply]; exact ht⟩

lemma even_step (n : ℕ) : C (2*n) = n := by
  simp [C]

lemma strip {n : ℕ} (h : Hit (2*n)) : Hit n := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero =>
    change 2*n = 1 at ht
    omega
  | succ t =>
    rw [Function.iterate_succ_apply, even_step] at ht
    exact ⟨t, ht⟩

lemma progression_iff : SolvedAP ↔ Collatz := by
  constructor
  · intro hp n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases he : n % 2 = 0
      · apply back
        rw [show C n = n/2 by simp [C, he]]
        exact ih (n/2) (by omega) (by omega)
      · apply back
        apply back
        rw [show C n = 2 * P (n/2) by
              simp only [C, if_neg he, P]
              omega, even_step]
        exact hp (n/2)
  · intro h j
    exact h (P j) (by unfold P; omega)

lemma propagate {j : ℕ} (h : ¬ Hit (P j)) : ¬ Hit (P (4*j+2)) := by
  intro hh
  rw [show P (4*j+2) = 2*(2*P j) by unfold P; omega] at hh
  exact h (strip (strip hh))

lemma B_mono (T : ℕ) : Monotone (B T) := by
  apply monotone_nat_of_le_succ
  intro i
  change B T i ≤ B T i + (if missed T i then 1 else 0)
  exact Nat.le_add_right _ _

lemma B_step (T j : ℕ) (h : ¬ Hit (P j)) : B T (j+1) = B T j + 1 := by
  have hn : ∀ t : ℕ, C^[t] (P j) ≠ 1 := fun t ht => h ⟨t, ht⟩
  have hm : missed T j = true := by
    unfold missed
    cases he : (List.range (T+1)).any (fun t => decide (C^[t] (P j) = 1)) with
    | false => rfl
    | true =>
      obtain ⟨t, _, ht⟩ := List.any_eq_true.mp he
      exact (hn t (of_decide_eq_true ht)).elim
  change B T j + (if missed T j then 1 else 0) = B T j + 1
  simp [hm]

lemma scale_large (n : ℕ) : n < 4^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma many (T j : ℕ) (h : ¬ Hit (P j)) (r : ℕ) :
    ∃ i : ℕ, ¬ Hit (P i) ∧ i < 4^(j+r) ∧ r ≤ B T i := by
  induction r with
  | zero => exact ⟨j, h, scale_large j, Nat.zero_le _⟩
  | succ r ih =>
    obtain ⟨i, hi, hsize, hc⟩ := ih
    refine ⟨4*i+2, propagate hi, ?_, ?_⟩
    · rw [← Nat.add_assoc, pow_succ]
      omega
    · have hle := B_mono T (show i+1 ≤ 4*i+2 by omega)
      rw [B_step T i hi] at hle
      omega

lemma lower (T j m : ℕ) (h : ¬ Hit (P j)) (hm : 2*j ≤ m) :
    m ≤ 2 * B T (4^m) := by
  obtain ⟨i, _, hs, hc⟩ := many T j h (m-j)
  rw [show j+(m-j) = m by omega] at hs
  have := B_mono T hs.le
  omega

end CollatzMonks
