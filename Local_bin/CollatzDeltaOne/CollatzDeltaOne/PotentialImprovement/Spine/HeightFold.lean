import CollatzDeltaOne.PotentialImprovement.Spine.Directed

namespace CollatzDeltaOne.PotentialImprovement

def heightFold (loss : ℕ) (rs : List (ℕ × ℕ)) (a : ℕ × ℕ) : ℕ × ℕ :=
  rs.foldl (fun a r =>
    let x := 342*512*10000*r.1-loss
    if 0 < x then (a.1+r.2*x,a.2+r.2) else a) a

def heightMass (loss : ℕ) (rs : List (ℕ × ℕ)) : ℕ :=
  (rs.map (fun r => r.2*(342*512*10000*r.1-loss))).sum

def heightActive (loss : ℕ) (rs : List (ℕ × ℕ)) : ℕ :=
  (rs.map (fun r =>
    if 0 < 342*512*10000*r.1-loss then r.2 else 0)).sum

theorem heightFold_decompose (loss : ℕ) (rs : List (ℕ × ℕ))
    (a : ℕ × ℕ) :
    heightFold loss rs a =
      (a.1+heightMass loss rs,a.2+heightActive loss rs) := by
  induction rs generalizing a with
  | nil => simp [heightFold,heightMass,heightActive]
  | cons r rs ih =>
    simp only [heightFold,List.foldl_cons] at *
    rw [ih]
    simp only [heightMass,heightActive,List.map_cons,List.sum_cons]
    split <;> rename_i h
    · simp [h,Nat.add_assoc]
    · have hz : 342*512*10000*r.1-loss = 0 := by omega
      simp [h,hz]

end CollatzDeltaOne.PotentialImprovement
