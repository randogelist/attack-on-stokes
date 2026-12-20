import Mathlib

/-!
# Telescoping estimates on dyadic blocks

For an arbitrary finite sample, peeling off the block (n, 2n] decreases
the distance to the largest sampled index. No limit of the potential
is required.
-/

set_option autoImplicit false

namespace FrontierPrime

private theorem finite_tail_of_blocks (w : ℕ → ℝ) (P : ℕ → ℝ) (N : ℕ)
    (hN : 1 ≤ N) (hw : ∀ i, 0 ≤ w i) (hp : ∀ n, N ≤ n → 0 ≤ P n)
    (hb : ∀ n, N ≤ n → (∑ i ∈ Finset.Ioc n (2 * n), w i) ≤ P n - P (2 * n))
    (s : Finset ℕ) (k n : ℕ) (hn : N ≤ n) (hs : ∀ i ∈ s, i ≤ k + n) :
    (∑ i ∈ s, if n < i then w i else 0) ≤ P n := by
  induction k generalizing n with
  | zero =>
      have hzero : (∑ i ∈ s, if n < i then w i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := hs i hi
        exact if_neg (by omega)
      rw [hzero]
      exact hp n hn
  | succ k ih =>
      have htail := ih (2 * n) (by omega) (by
        intro i hi
        have := hs i hi
        omega)
      have hblock :
          (∑ i ∈ s, if n < i ∧ i ≤ 2 * n then w i else 0) ≤ P n - P (2 * n) := by
        rw [← Finset.sum_filter]
        apply le_trans _ (hb n hn)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_Ioc.mpr (Finset.mem_filter.mp hi).2
        · intro i _ _
          exact hw i
      calc
        _ = ∑ i ∈ s, ((if n < i ∧ i ≤ 2 * n then w i else 0) +
            (if 2 * n < i then w i else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases h : i ≤ 2 * n
          · simp [h, not_lt.mpr h]
          · have hni : n < i := by omega
            simp [h, hni, not_le.mp h]
        _ ≤ P n - P (2 * n) + P (2 * n) := by
          rw [Finset.sum_add_distrib]
          exact add_le_add hblock htail
        _ = P n := sub_add_cancel _ _

/-- A nonnegative potential paying for every dyadic block bounds each
strict tail and implies summability of the entire nonnegative sequence. -/
theorem summable_tail_of_blocks (w : ℕ → ℝ) (P : ℕ → ℝ) (N : ℕ)
    (hN : 1 ≤ N) (hw : ∀ i, 0 ≤ w i) (hp : ∀ n, N ≤ n → 0 ≤ P n)
    (hb : ∀ n, N ≤ n → (∑ i ∈ Finset.Ioc n (2 * n), w i) ≤ P n - P (2 * n)) :
    Summable w ∧ ∀ n : ℕ, N ≤ n → (∑' i : ℕ, if n < i then w i else 0) ≤ P n := by
  have tail (n : ℕ) (hn : N ≤ n) (s : Finset ℕ) :
      (∑ i ∈ s, if n < i then w i else 0) ≤ P n := by
    apply finite_tail_of_blocks w P N hN hw hp hb s (s.sup id) n hn
    intro i hi
    have h : i ≤ s.sup id := Finset.le_sup (f := id) hi
    omega
  have whole (s : Finset ℕ) :
      (∑ i ∈ s, w i) ≤ (∑ i ∈ Finset.range (N + 1), w i) + P N := by
    calc
      _ = ∑ i ∈ s, ((if i ≤ N then w i else 0) + (if N < i then w i else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ≤ N
        · simp [h, not_lt.mpr h]
        · simp [h, not_le.mp h]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ (tail N le_rfl s)
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
        · intro i _ _
          exact hw i
  refine ⟨Real.summable_of_sum_le hw whole, ?_⟩
  intro n hn
  have hs : Summable (fun i : ℕ => if n < i then w i else 0) := by
    refine Real.summable_of_sum_le ?_ (tail n hn)
    intro i
    split
    · exact hw i
    · exact le_rfl
  exact le_of_tendsto hs.hasSum (Filter.Eventually.of_forall (tail n hn))

end FrontierPrime
