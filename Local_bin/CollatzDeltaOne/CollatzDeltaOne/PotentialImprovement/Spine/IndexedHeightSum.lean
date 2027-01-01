import CollatzDeltaOne.PotentialImprovement.Spine.HeightFold

namespace CollatzDeltaOne.PotentialImprovement

theorem indexedListSum (rs : List (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    (rs.map f).sum = ∑ i : Fin rs.length, f (rs.get i) := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    change f r + (∑ i : Fin rs.length, f (rs.get i)) =
      ∑ i : Fin (rs.length+1), f ((r::rs).get i)
    rw [Fin.sum_univ_succ]
    rfl

theorem indexedHeightMass (loss : ℕ) (rs : List (ℕ × ℕ)) :
    heightMass loss rs =
      ∑ i : Fin rs.length, (rs.get i).2*(342*512*10000*(rs.get i).1-loss) := by
  exact indexedListSum rs _

theorem indexedHeightActive (loss : ℕ) (rs : List (ℕ × ℕ)) :
    heightActive loss rs =
      ∑ i : Fin rs.length,
        if 0 < 342*512*10000*(rs.get i).1-loss then (rs.get i).2 else 0 := by
  exact indexedListSum rs _

end CollatzDeltaOne.PotentialImprovement
