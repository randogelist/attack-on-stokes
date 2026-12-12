import Mathlib

/-! Divisors above A when the dividend is at most 3A. -/
namespace UniformOddZeta.Distance

theorem divisor_cases (A d m : ℕ) (hd : d ≤ 3 * A) (hm : m ∈ Finset.Ioc A d) :
    m ∣ d ↔ m = d ∨ (m = d / 2 ∧ 2 ∣ d) := by
  obtain ⟨ha, hm'⟩ := Finset.mem_Ioc.mp hm
  constructor
  · rintro ⟨q, hq⟩
    have hlt : q < 3 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left m h
      omega
    have hc : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · rw [mul_zero] at hq
      omega
    · rw [mul_one] at hq
      exact Or.inl hq.symm
    · rw [Nat.mul_comm m 2] at hq
      exact Or.inr ⟨by omega, ⟨m, hq⟩⟩
  · rintro (he | ⟨he, ⟨q, hq⟩⟩)
    · subst m
      exact dvd_refl d
    · exact ⟨2, by omega⟩

theorem two_multiples (f : ℕ → ℝ) (A d : ℕ) (hd : d ≤ 3 * A) :
    (∑ m ∈ Finset.Ioc A d, if m ∣ d then f m else 0) =
      (if A < d then f d else 0) + (if 2 * A < d ∧ 2 ∣ d then f (d / 2) else 0) := by
  calc
    _ = ∑ m ∈ Finset.Ioc A d,
          ((if m = d then f m else 0) +
            (if m = d / 2 then (if 2 ∣ d then f m else 0) else 0)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [divisor_cases A d m hd hm]
      have hp := Finset.mem_Ioc.mp hm
      by_cases he : m = d
      · subst m
        simp [show d ≠ d / 2 by omega]
      · simp only [he, false_or, if_false, zero_add]
        by_cases hh : m = d / 2 <;> simp [hh]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ d f,
        Finset.sum_ite_eq' _ (d / 2) (fun m => if 2 ∣ d then f m else 0)]
      simp only [Finset.mem_Ioc, show d / 2 ≤ d by omega, le_refl, and_true]
      by_cases h : 2 ∣ d
      · have ht : A < d / 2 ↔ 2 * A < d := by omega
        simp only [ht, h, if_true, and_true]
      · simp [h]

end UniformOddZeta.Distance
