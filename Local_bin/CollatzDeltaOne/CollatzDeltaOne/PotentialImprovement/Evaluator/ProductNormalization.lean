import CollatzDeltaOne.PotentialImprovement.Evaluator.RowNormalization

namespace CollatzDeltaOne.PotentialImprovement

theorem exactProduct_append (xs ys : List (ℕ × ℕ)) :
    exactProduct (xs ++ ys) = exactProduct xs * exactProduct ys := by
  induction xs with
  | nil => simp [exactProduct]
  | cons r rs ih => simp only [List.cons_append, exactProduct, ih]; ring

theorem exactProduct_replicate (n : ℕ) (r : ℕ × ℕ) :
    exactProduct (List.replicate n r) = ((r.1 : ℝ)/r.2)^n := by
  induction n with
  | zero => simp [exactProduct]
  | succ n ih =>
    rw [List.replicate_succ, exactProduct, ih, pow_succ]
    ring

end CollatzDeltaOne.PotentialImprovement
