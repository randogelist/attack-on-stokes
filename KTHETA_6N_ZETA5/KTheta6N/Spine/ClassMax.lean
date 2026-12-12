import KTheta6N.Spine.HighAssembly

/-!
# Upper bounds for the actual nonzero square classes

In the high band the quotient on division by p is either one or two.
The inequalities also hold for composite p. Cardinalities are estimated
by inclusion, so there is no need to assume distinct representatives.
-/

open Finset KTheta

namespace KTheta6N.HighGroups

/-- All four possible high labels, before restricting the protected classes. -/
theorem key_high_iff {n p s a : ℕ} (h3 : 3 * n < p) (hs : s ∈ Icc 1 (p / 2))
    (ha : p < a) (ha8 : a ≤ 8 * n) :
    key p a = s ↔ a = p + s ∨ a = 2 * p - s ∨ a = 2 * p + s ∨ a = 3 * p - s := by
  obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
  unfold key
  rw [Nat.mod_eq_sub_mod ha.le]
  by_cases h : a < 2 * p
  · rw [Nat.mod_eq_of_lt (show a - p < p by omega), min_def]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (show p ≤ a - p by omega),
        Nat.mod_eq_of_lt (show a - p - p < p by omega), min_def]
    split_ifs <;> omega

/-- The fourth label exceeds 8n whenever 1 ≤ s ≤ n. -/
theorem mem_protected_iff {n p s a : ℕ} (h3 : 3 * n < p) (hs : s ∈ Icc 1 n) :
    a ∈ (Family.poles n).filter (fun b => p < b ∧ key p b = s) ↔
      a ≤ 8 * n ∧ (a = p + s ∨ a = 2 * p - s ∨ a = 2 * p + s) := by
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hs
  have hs' : s ∈ Icc 1 (p / 2) := Finset.mem_Icc.mpr ⟨hs1, by omega⟩
  simp only [Family.poles, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, ha8⟩, ha, he⟩
    have h := (key_high_iff h3 hs' ha ha8).mp he
    omega
  · rintro ⟨ha8, he⟩
    have ha : p < a := by omega
    exact ⟨⟨by omega, ha8⟩, ha, (key_high_iff h3 hs' ha ha8).mpr (by omega)⟩

private theorem card_three_le (a b c : ℕ) :
    ({a, b, c} : Finset ℕ).card ≤ 3 := by
  have h₁ := Finset.card_insert_le a ({b, c} : Finset ℕ)
  have h₂ := Finset.card_insert_le b ({c} : Finset ℕ)
  rw [Finset.card_singleton] at h₂
  omega

private theorem card_four_le (a b c d : ℕ) :
    ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
  have h₁ := Finset.card_insert_le a ({b, c, d} : Finset ℕ)
  have h₂ := card_three_le b c d
  omega

theorem k_le_three {n p : ℕ} (h3 : 3 * n < p) (s : ℕ)
    (hs : s ∈ protectedClasses n p) : k n p s ≤ 3 := by
  obtain ⟨hact, hsn⟩ := Finset.mem_filter.mp hs
  have hs' : s ∈ Icc 1 (p / 2) := (Finset.mem_filter.mp hact).1
  have hsN : s ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs').1, hsn⟩
  have hsub : (Family.poles n).filter (fun a => p < a ∧ key p a = s) ⊆
      ({p + s, 2 * p - s, 2 * p + s} : Finset ℕ) := by
    intro a ha
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      ((mem_protected_iff h3 hsN).mp ha).2
  have hc := (Finset.card_le_card hsub).trans (card_three_le _ _ _)
  unfold k highs
  exact_mod_cast hc

theorem k_le_four {n p : ℕ} (h3 : 3 * n < p) (s : ℕ)
    (hs : s ∈ unprotectedClasses n p) : k n p s ≤ 4 := by
  have hact : s ∈ active n p := (Finset.mem_filter.mp hs).1
  have hs' : s ∈ Icc 1 (p / 2) := (Finset.mem_filter.mp hact).1
  have hsub : (Family.poles n).filter (fun a => p < a ∧ key p a = s) ⊆
      ({p + s, 2 * p - s, 2 * p + s, 3 * p - s} : Finset ℕ) := by
    intro a ha
    obtain ⟨haS, hap, he⟩ := Finset.mem_filter.mp ha
    have ha8 : a ≤ 8 * n := (Finset.mem_Icc.mp haS).2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (key_high_iff h3 hs' hap ha8).mp he
  have hc := (Finset.card_le_card hsub).trans (card_four_le _ _ _ _)
  unfold k highs
  exact_mod_cast hc

end KTheta6N.HighGroups
