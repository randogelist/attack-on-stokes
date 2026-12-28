import GL2WienerIkehara.Applications

/-! A finite obstruction to cancellation. Use the coefficients of det(1-TB)
for e, and the traces of powers of B for p. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts

/-- Only the Newton recurrences through the dimension enter. -/
theorem newton_obstruction {N : ℕ} (hN : 0 < N) (e p : ℕ → ℂ)
    (hu : e 0 = 1) (hd : ‖e N‖ = 1)
    (recurrence : ∀ k : ℕ, 0 < k → k ≤ N →
      (k : ℂ) * e k = -∑ j ∈ Finset.range k, e j * p (k - j)) :
    ∃ r : ℕ, 0 < r ∧ r ≤ N ∧ 1 ≤ ‖p r‖ := by
  by_contra hn
  have hp (r : ℕ) (hr : 0 < r) (hrN : r ≤ N) : ‖p r‖ < 1 :=
    lt_of_not_ge (fun h => hn ⟨r, hr, hrN, h⟩)
  have he (k : ℕ) (hk : 0 < k) (hkN : k ≤ N) : ‖e k‖ < 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have lt (j : ℕ) (hj : j ∈ Finset.range k) : ‖e j * p (k - j)‖ < 1 := by
        have hjk : j < k := Finset.mem_range.mp hj
        have hj1 : ‖e j‖ ≤ 1 := by
          by_cases h : j = 0
          · simp [h, hu]
          · exact (ih j hjk (Nat.pos_of_ne_zero h) (hjk.le.trans hkN)).le
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hj1 (norm_nonneg _)).trans_lt
          (by rw [one_mul]; exact hp _ (Nat.sub_pos_of_lt hjk) ((Nat.sub_le _ _).trans hkN))
      have hsum : (∑ j ∈ Finset.range k, ‖e j * p (k - j)‖) <
          ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j hj => (lt j hj).le)
          ⟨0, Finset.mem_range.mpr hk, lt 0 (Finset.mem_range.mpr hk)⟩
      have hh : (k : ℝ) * ‖e k‖ < (k : ℝ) * 1 := by
        calc
          _ = ‖(k : ℂ) * e k‖ := by rw [norm_mul, RCLike.norm_natCast]
          _ = ‖∑ j ∈ Finset.range k, e j * p (k - j)‖ := by
            rw [recurrence k hk hkN, norm_neg]
          _ ≤ ∑ j ∈ Finset.range k, ‖e j * p (k - j)‖ := norm_sum_le _ _
          _ < ∑ _j ∈ Finset.range k, (1 : ℝ) := hsum
          _ = _ := by simp
      exact lt_of_mul_lt_mul_left hh (Nat.cast_nonneg k)
  exact (he N hN le_rfl).ne hd

end GL2RankinSelbergProducts
end
