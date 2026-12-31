import CollatzDeltaOne.PotentialImprovement.Evaluator.FixedRows

namespace CollatzDeltaOne.PotentialImprovement.Evaluator

theorem uRows_den_pos (K : ℕ) :
    ∀ r ∈ uRows K, 0 < r.2 := by
  intro r hr
  simp only [uRows, rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h|h|h|h|h <;> subst r <;> simp only <;> positivity

theorem fRows_den_pos (K : ℕ) (hK : 0 < K) :
    ∀ r ∈ fRows K, 0 < r.2 := by
  intro r hr
  simp [fRows, rows, List.mem_replicate] at hr
  rcases hr with h|h|h|h|h|h|h <;> subst r <;> norm_num <;> positivity

end CollatzDeltaOne.PotentialImprovement.Evaluator
