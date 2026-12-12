import KTheta6N.Spine.HighAssembly

/-!
# Counting the nonzero high classes

Every high pole lies in exactly one fiber of the key map. In the high
band the only possible high pole with key zero is twice the modulus.
The two counting identities do not require primality.
-/

open Finset KTheta
open scoped BigOperators

namespace KTheta6N.HighGroups

/-- Extending the protected sum to the full interval adds only zero terms. -/
theorem protectedSum_Icc {n p : ℕ} (h3 : 3 * n < p) :
    (∑ s ∈ protectedClasses n p, k n p s) = ∑ s ∈ Icc 1 n, k n p s := by
  apply Finset.sum_subset
  · intro s hs
    simp only [protectedClasses, active, mem_filter, mem_Icc] at hs ⊢
    omega
  · intro s hs hnot
    have hk : 0 ≤ k n p s := by
      unfold k highs
      exact Int.ofNat_nonneg _
    simp only [protectedClasses, active, mem_filter, mem_Icc] at hs hnot
    omega

private theorem classKey_le_half (p a : ℕ) : key p a ≤ p / 2 := by
  unfold key
  by_cases h : a % p ≤ p / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by omega)

/-- On (p,8n] there can be only one further multiple of p. -/
private theorem high_zero_iff_twice {n p a : ℕ} (h3 : 3 * n < p)
    (hpa : p < a) (ha8 : a ≤ 8 * n) : key p a = 0 ↔ a = 2 * p := by
  by_cases h : a < 2 * p
  · have hr : a % p = a - p := by
      rw [Nat.mod_eq_sub_mod hpa.le, Nat.mod_eq_of_lt (show a - p < p by omega)]
    rw [key, hr, min_def]
    split <;> omega
  · have hr : a % p = a - p - p := by
      rw [Nat.mod_eq_sub_mod hpa.le,
        Nat.mod_eq_sub_mod (show p ≤ a - p by omega),
        Nat.mod_eq_of_lt (show a - p - p < p by omega)]
    rw [key, hr, min_def]
    split <;> omega

private theorem high_zero_count {n p : ℕ} (h3 : 3 * n < p) :
    k n p 0 = if p ≤ 4 * n then 1 else 0 := by
  let Z := (Family.poles n).filter (fun a => p < a ∧ key p a = 0)
  have hz : ∀ a, a ∈ Z ↔ a = 2 * p ∧ p ≤ 4 * n := by
    intro a
    simp only [Z, mem_filter, Family.poles, mem_Icc]
    constructor
    · rintro ⟨⟨_, ha8⟩, hpa, hzero⟩
      have ha := (high_zero_iff_twice h3 hpa ha8).mp hzero
      omega
    · rintro ⟨rfl, h4⟩
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      exact (high_zero_iff_twice h3 (show p < 2 * p by omega) (by omega)).mpr rfl
  change (Z.card : ℤ) = _
  by_cases h4 : p ≤ 4 * n
  · have he : Z = {2 * p} := by
      ext a
      rw [hz, mem_singleton]
      simp only [h4, and_true]
    simp [he, h4]
  · have he : Z = ∅ := by
      ext a
      rw [hz]
      simp [h4]
    simp [he, h4]

/-- Partition the actual high poles into the zero class and the nonempty
nonzero classes. The modulus itself is excluded by the strict inequality. -/
private theorem all_high_fibers {n p : ℕ} (h3 : 3 * n < p) :
    k n p 0 + (∑ s ∈ active n p, k n p s) = ((8 * n - p : ℕ) : ℤ) := by
  let B := (Family.poles n).filter (fun a => p < a)
  have hm : ∀ a ∈ B, key p a ∈ insert 0 (active n p) := by
    intro a ha
    obtain ⟨hap, hpa⟩ := Finset.mem_filter.mp ha
    by_cases hz : key p a = 0
    · exact Finset.mem_insert.mpr (.inl hz)
    · refine Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, classKey_le_half p a⟩, ?_⟩))
      have hmem : a ∈ (Family.poles n).filter (fun b => p < b ∧ key p b = key p a) :=
        Finset.mem_filter.mpr ⟨hap, hpa, rfl⟩
      have hcard := Finset.card_pos.mpr ⟨a, hmem⟩
      unfold k highs
      omega
  have hf : (∑ s ∈ insert 0 (active n p), k n p s) = (B.card : ℤ) := by
    simpa only [k, highs, B, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      using Finset.sum_fiberwise_of_maps_to hm (fun _ : ℕ => (1 : ℤ))
  have h0 : 0 ∉ active n p := by simp [active]
  have hB : B = Ioc p (8 * n) := by
    ext a
    simp only [B, mem_filter, Family.poles, mem_Icc, mem_Ioc]
    omega
  rw [Finset.sum_insert h0, hB, Nat.card_Ioc] at hf
  exact hf

/-- The nonzero classes together contain exactly the prescribed number H′
of high labels, including the boundary p = 4n. -/
theorem totalSum_eq {n p : ℕ} (h3 : 3 * n < p) (h8 : p ≤ 8 * n) :
    (∑ s ∈ protectedClasses n p, k n p s) +
      (∑ s ∈ unprotectedClasses n p, k n p s) = highLabelCount n p := by
  have hu : unprotectedClasses n p = (active n p).filter (fun s => ¬ s ≤ n) := by
    ext s
    simp only [unprotectedClasses, mem_filter, not_le]
  rw [protectedClasses, hu, Finset.sum_filter_add_sum_filter_not]
  have hf := all_high_fibers h3
  rw [high_zero_count h3, Nat.cast_sub h8, Nat.cast_mul, Nat.cast_ofNat] at hf
  unfold highLabelCount
  by_cases h4 : p ≤ 4 * n
  · rw [if_pos h4] at hf ⊢
    omega
  · rw [if_neg h4] at hf ⊢
    omega

end KTheta6N.HighGroups
