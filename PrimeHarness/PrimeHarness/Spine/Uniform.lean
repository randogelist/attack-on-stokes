import Mathlib

/-!
For a finite family of real values, distinct residues modulo one give a
uniform positive gap. No witness for the minimum is required as input.
-/
set_option autoImplicit false

namespace PrimeHarness

private theorem point_gap (x : ℝ) (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℤ, δ ≤ |x - (k : ℝ)| := by
  have h₀ : 0 < x - (⌊x⌋ : ℝ) :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) (hx ⌊x⌋).symm)
  have h₁ : 0 < (⌊x⌋ : ℝ) + 1 - x :=
    sub_pos.mpr (Int.lt_floor_add_one x)
  refine ⟨min (x - (⌊x⌋ : ℝ)) ((⌊x⌋ : ℝ) + 1 - x), lt_min h₀ h₁, ?_⟩
  intro k
  rcases le_or_gt k ⌊x⌋ with hk | hk
  · have hkr : (k : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hk
    exact (min_le_left _ _).trans ((sub_le_sub_left hkr x).trans (le_abs_self _))
  · have hki : ⌊x⌋ + 1 ≤ k := by omega
    have hkr : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hki
    rw [abs_sub_comm x (k : ℝ)]
    exact (min_le_right _ _).trans ((sub_le_sub_right hkr x).trans (le_abs_self _))

/-- The extra candidate 1 handles the empty family and diagonal pairs. -/
theorem uniform_gap {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (h : ∀ a b, a ≠ b → ∀ k : ℤ, v a - v b ≠ (k : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, a ≠ b → ∀ k : ℤ, δ ≤ |v a - v b - (k : ℝ)| := by
  classical
  have localGap : ∀ p : ι × ι, ∃ r : ℝ, 0 < r ∧
      (p.1 ≠ p.2 → ∀ k : ℤ, r ≤ |v p.1 - v p.2 - (k : ℝ)|) := by
    intro p
    by_cases he : p.1 = p.2
    · exact ⟨1, zero_lt_one, fun hne => (hne he).elim⟩
    · obtain ⟨r, hr, hg⟩ := point_gap (v p.1 - v p.2) (h p.1 p.2 he)
      exact ⟨r, hr, fun _ => hg⟩
  choose r hr hg using localGap
  let R : Finset ℝ := insert 1 (Finset.univ.image r)
  have hn : R.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨R.min' hn, ?_, ?_⟩
  · have hm : R.min' hn ∈ insert 1 (Finset.univ.image r) := Finset.min'_mem R hn
    rcases Finset.mem_insert.mp hm with h₁ | h₂
    · rw [h₁]
      exact zero_lt_one
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp h₂
      rw [← hp]
      exact hr p
  · intro a b hab k
    have hm : r (a, b) ∈ R :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem r (Finset.mem_univ _)))
    exact (Finset.min'_le R _ hm).trans (hg (a, b) hab k)

end PrimeHarness
