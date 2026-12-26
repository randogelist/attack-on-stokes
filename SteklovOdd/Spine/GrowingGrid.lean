import Spine.GrowingEdge
import Spine.CoreGrid

/-! The rightmost triples with (n − i)⁵ ≤ n already have strict midpoint
inequalities. The unresolved tests lie outside this growing range. -/

namespace SteklovOdd

def InnerGrid (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i + 4 < n → n < (n - i) ^ 5 →
    MatrixWitness (n ^ 3) (meshPoint n i) (meshPoint n (i + 1))
      (meshPoint n (i + 2)) (1 / (n : ℝ) ^ 3)

theorem coreGrid_iff_inner (n : ℕ) : CoreGrid n ↔ InnerGrid n := by
  constructor
  · exact fun h i hi hin _ => h i hi hin
  · intro h i hi hin
    rcases lt_or_ge n ((n - i) ^ 5) with hk | hk
    · exact h i hi hin hk
    have hi₂ : i + 2 < n := by omega
    have hx := meshPoint_interior hi (by omega : i < n)
    have hy := meshPoint_interior (Nat.succ_pos i) (by omega : i + 1 < n)
    have hz := meshPoint_interior (by omega : 0 < i + 2) hi₂
    have hw := midpoint_matrix_witness (pow_pos (by omega : 0 < n) 3) hx hy hz
      (oddCosRecip_growing_midpoint hi hi₂ hk).le
    rw [Nat.cast_pow] at hw
    obtain ⟨u, hu⟩ := hw
    exact fun v w => ⟨u, hu v w⟩

theorem oddCosRecip_concave_iff_inner :
    ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip ↔ ∀ M : ℕ, ∃ n ≥ M, InnerGrid n := by
  rw [oddCosRecip_concave_iff_core]
  simp only [coreGrid_iff_inner]

/-- If concavity fails, every sufficiently large grid has an obstruction
whose left index is more than the fifth root of n steps from the right. -/
theorem inner_obstructions_of_not_concave
    (h : ¬ ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip) :
    ∃ M : ℕ, ∀ n ≥ M, ∃ i : ℕ, 0 < i ∧ i + 4 < n ∧ n < (n - i) ^ 5 ∧
      ∃ v w : Fin (n ^ 3) → ℝ, ∀ u : Fin (n ^ 3) → ℝ,
        2 * matrixRatio (meshPoint n (i + 1)) u + 1 / (n : ℝ) ^ 3 ≤
          matrixRatio (meshPoint n i) v + matrixRatio (meshPoint n (i + 2)) w := by
  have hf := mt oddCosRecip_concave_iff_inner.mpr h
  obtain ⟨M, hM⟩ := not_forall.mp hf
  refine ⟨M, ?_⟩
  intro n hn
  have hfail : ¬ InnerGrid n := fun hp => hM ⟨n, hn, hp⟩
  obtain ⟨i, hi⟩ := not_forall.mp hfail
  obtain ⟨hi₀, hi⟩ := Classical.not_imp.mp hi
  obtain ⟨hin, hi⟩ := Classical.not_imp.mp hi
  obtain ⟨hk, hbad⟩ := Classical.not_imp.mp hi
  obtain ⟨v, hv⟩ := not_forall.mp hbad
  obtain ⟨w, hw⟩ := not_forall.mp hv
  exact ⟨i, hi₀, hin, hk, v, w, fun u => le_of_not_gt (fun hu => hw ⟨u, hu⟩)⟩

end SteklovOdd
