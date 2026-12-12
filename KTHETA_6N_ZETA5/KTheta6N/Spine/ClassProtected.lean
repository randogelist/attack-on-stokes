import KTheta6N.Spine.ClassMax
import KTheta6N.Spine.ClassTotal

/-!
# Exact count of high labels in protected classes

For offsets from 1 through n, the three possible high representatives
are p+s, 2p-s and 2p+s. The two increasing branches contribute initial
intervals. The decreasing branch contributes a final interval, including
the offset where the representative is exactly 8n.
-/

open Finset KTheta
open scoped BigOperators

namespace KTheta6N.HighGroups

theorem k_protected_indicators {n p s : ℕ} (h3 : 3 * n < p) (hs : s ∈ Icc 1 n) :
    k n p s =
      (if p + s ≤ 8 * n then (1 : ℤ) else 0) +
      (if 2 * p - s ≤ 8 * n then (1 : ℤ) else 0) +
      (if 2 * p + s ≤ 8 * n then (1 : ℤ) else 0) := by
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hf : (Family.poles n).filter (fun a => p < a ∧ key p a = s) =
      ({p + s, 2 * p - s, 2 * p + s} : Finset ℕ).filter (fun a => a ≤ 8 * n) := by
    ext a
    rw [mem_protected_iff h3 hs, Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact and_comm
  have h₁ : p + s ∉ ({2 * p - s, 2 * p + s} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h₂ : 2 * p - s ∉ ({2 * p + s} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  calc
    k n p s = ∑ a ∈ ({p + s, 2 * p - s, 2 * p + s} : Finset ℕ),
        (if a ≤ 8 * n then (1 : ℤ) else 0) := by
      unfold k highs
      rw [hf, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton, add_assoc]

private theorem protected_plus_count (n d : ℕ) :
    (∑ s ∈ Icc 1 n, (if d + s ≤ 8 * n then (1 : ℤ) else 0)) =
      ((min n (8 * n - d) : ℕ) : ℤ) := by
  have h : (Icc 1 n).filter (fun s => d + s ≤ 8 * n) =
      Icc 1 (min n (8 * n - d)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_Icc, Nat.add_sub_cancel]

private theorem protected_minus_count (n p : ℕ) :
    (∑ s ∈ Icc 1 n, (if 2 * p - s ≤ 8 * n then (1 : ℤ) else 0)) =
      ((n + 1 - max 1 (2 * p - 8 * n) : ℕ) : ℤ) := by
  have h : (Icc 1 n).filter (fun s => 2 * p - s ≤ 8 * n) =
      Icc (max 1 (2 * p - 8 * n)) n := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
    omega
  rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]

/-- The exact protected count holds throughout the band, including composite p. -/
theorem protectedSum_eq {n p : ℕ} (h3 : 3 * n < p) (h8 : p ≤ 8 * n) :
    (∑ s ∈ protectedClasses n p, k n p s) = highProtectedCount n p := by
  rw [protectedSum_Icc h3]
  calc
    _ = ∑ s ∈ Icc 1 n,
        ((if p + s ≤ 8 * n then (1 : ℤ) else 0) +
         (if 2 * p - s ≤ 8 * n then (1 : ℤ) else 0) +
         (if 2 * p + s ≤ 8 * n then (1 : ℤ) else 0)) := by
      exact Finset.sum_congr rfl fun _ hs => k_protected_indicators h3 hs
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        protected_plus_count n p, protected_minus_count n p,
        protected_plus_count n (2 * p)]
      unfold highProtectedCount
      split_ifs <;> omega

end KTheta6N.HighGroups
