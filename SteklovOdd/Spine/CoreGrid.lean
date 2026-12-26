import Spine.Penultimate

/-! On arbitrarily fine grids the last two triples need no further proof. -/

namespace SteklovOdd

def CoreGrid (n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i + 4 < n →
    MatrixWitness (n ^ 3) (meshPoint n i) (meshPoint n (i + 1))
      (meshPoint n (i + 2)) (1 / (n : ℝ) ^ 3)

theorem remainingGrid_iff_core {n : ℕ} (hn : 18 ≤ n) : RemainingGrid n ↔ CoreGrid n := by
  constructor
  · exact fun h i hi hin => h i hi (by omega)
  · intro h i hi hin
    by_cases hpen : i + 4 = n
    · obtain ⟨u, hu⟩ := penultimate_matrix_witness hn hpen
      exact fun v w => ⟨u, hu v w⟩
    · exact h i hi (by omega)

theorem gridPass_iff_core {n : ℕ} (hn : 18 ≤ n) : GridPass n ↔ CoreGrid n :=
  (gridPass_iff_remaining n).trans (remainingGrid_iff_core hn)

/-- The quantified tests now end at i = n − 5. The cutoff at n = 18
costs no generality because the scales may be chosen arbitrarily large. -/
theorem oddCosRecip_concave_iff_core :
    ConcaveOn ℝ (Set.Ioo 0 1) oddCosRecip ↔ ∀ M : ℕ, ∃ n ≥ M, CoreGrid n := by
  rw [oddCosRecip_concave_iff_remaining]
  constructor
  · intro h M
    obtain ⟨n, hn, ht⟩ := h (max M 18)
    exact ⟨n, (le_max_left _ _).trans hn,
      (remainingGrid_iff_core ((le_max_right _ _).trans hn)).mp ht⟩
  · intro h M
    obtain ⟨n, hn, ht⟩ := h (max M 18)
    exact ⟨n, (le_max_left _ _).trans hn,
      (remainingGrid_iff_core ((le_max_right _ _).trans hn)).mpr ht⟩

end SteklovOdd
