import Mathlib

/-! A decreasing measure for reducing the high exponents of an alternant. -/
namespace UniformOddZeta.Alternant

def excess {k : ℕ} (e : Fin k → ℕ) : ℕ :=
  ∑ i, (e i + 1 - k)

/-- Lowering a high exponent strictly decreases the measure even when the
new exponent falls below the threshold. No injectivity is needed here. -/
theorem excess_update_lt {k : ℕ} (e : Fin k → ℕ) (i : Fin k) (n : ℕ)
    (hi : k ≤ e i) (hn : 0 < n) :
    excess (Function.update e i (e i - n)) < excess e := by
  unfold excess
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ _, ?_⟩
  · intro j _
    by_cases h : j = i
    · subst j
      rw [Function.update_self]
      omega
    · simp only [Function.update_of_ne h, le_refl]
  · rw [Function.update_self]
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    omega

/-- Distinct high exponents map injectively into the interval [k,k+b).
There are at most b of them and each contributes at most b. -/
theorem excess_le_sq {k : ℕ} (e : Fin k → ℕ) (b : ℕ)
    (he : Function.Injective e) (hb : ∀ i, e i < k + b) :
    excess e ≤ b ^ 2 := by
  let s := Finset.univ.filter (fun i => k ≤ e i)
  have hc : s.card ≤ (Finset.Ico k (k + b)).card := by
    refine Finset.card_le_card_of_injOn e ?_ he.injOn
    intro i hi
    have hki : k ≤ e i := (Finset.mem_filter.mp (show i ∈ s from hi)).2
    exact Finset.mem_Ico.mpr ⟨hki, hb i⟩
  rw [Nat.card_Ico] at hc
  have hs : s.card ≤ b := by omega
  calc
    excess e = ∑ i ∈ s, (e i + 1 - k) := by
      unfold excess
      symm
      refine Finset.sum_subset (Finset.subset_univ s) ?_
      intro i hi hnot
      have hlt : ¬ k ≤ e i := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
      omega
    _ ≤ ∑ _i ∈ s, b := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := hb i
      omega
    _ = s.card * b := by simp [nsmul_eq_mul]
    _ ≤ b ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right b hs

end UniformOddZeta.Alternant
