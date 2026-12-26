import LihWang.Spine.Rows
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Direct expansion of the unnormalized permanent along the segment from J to A. -/


namespace LihWang

noncomputable def line {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  Matrix.permanent ((1 - t) • J n + t • A)

noncomputable def coeff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    if k = s.card then
      (∏ i ∈ s, (A (σ i) i - J n (σ i) i)) *
        (∏ i ∈ Finset.univ \ s, J n (σ i) i)
    else 0

theorem line_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    line A 0 = (J n).permanent := by
  simp [line]

theorem line_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    line A 1 = A.permanent := by
  simp [line]

theorem line_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    line A t = ∑ k ∈ Finset.range (n + 4), coeff A k * t ^ k := by
  unfold line Matrix.permanent coeff
  simp only [Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [Finset.sum_comm]
  symm
  calc
    _ = ∏ i : Fin n, ((A (σ i) i - J n (σ i) i) * t + J n (σ i) i) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    _ = _ := by
      rw [Finset.prod_add (fun i => (A (σ i) i - J n (σ i) i) * t)
        (fun i => J n (σ i) i) Finset.univ]
      refine Finset.sum_congr rfl ?_
      intro s _
      have hs : s.card ≤ n := by
        simpa using Finset.card_le_card (Finset.subset_univ s)
      have hmem : s.card ∈ Finset.range (n + 4) :=
        Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single_of_mem s.card hmem]
      · rw [if_pos rfl, Finset.prod_mul_distrib, Finset.prod_const]
        ring
      · intro k _ hne
        rw [if_neg hne, zero_mul]

/-- Every monomial of degree greater than the support size selects a uniform row. -/
theorem coeff_vanish {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hs : RowSupport A r) {k : ℕ} (hk : r < k) : coeff A k = 0 := by
  obtain ⟨I, hcard, hout⟩ := hs
  unfold coeff
  refine Finset.sum_eq_zero ?_
  intro σ _
  refine Finset.sum_eq_zero ?_
  intro s _
  by_cases h : k = s.card
  · rw [if_pos h]
    have hex : ∃ i ∈ s, σ i ∉ I := by
      by_contra hnone
      have hsub : s.image σ ⊆ I := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        by_contra hmiss
        exact hnone ⟨i, hi, hmiss⟩
      have hle := (Finset.card_le_card hsub).trans hcard
      rw [Finset.card_image_of_injective s σ.injective, ← h] at hle
      exact (not_le_of_gt hk) hle
    obtain ⟨i, hi, hmiss⟩ := hex
    have hz : (∏ j ∈ s, (A (σ j) j - J n (σ j) j)) = 0 :=
      Finset.prod_eq_zero hi (sub_eq_zero.mpr (hout (σ i) hmiss i))
    rw [hz, zero_mul]
  · rw [if_neg h]

end LihWang
