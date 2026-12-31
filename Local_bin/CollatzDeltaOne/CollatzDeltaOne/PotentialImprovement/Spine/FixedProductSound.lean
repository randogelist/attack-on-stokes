import CollatzDeltaOne.PotentialImprovement.Spine.FixedProduct

namespace CollatzDeltaOne.PotentialImprovement

noncomputable def exactProduct : List (ℕ × ℕ) → ℝ
  | [] => 1
  | r :: rs => ((r.1 : ℝ)/r.2) * exactProduct rs

def recursiveDown (P : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => P
  | r :: rs => mulDown P (ratioDown P r.1 r.2) (recursiveDown P rs)

def recursiveUp (P : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => P
  | r :: rs => mulUp P (ratioUp P r.1 r.2) (recursiveUp P rs)

theorem exactProduct_nonneg (rs : List (ℕ × ℕ)) :
    0 ≤ exactProduct rs := by
  induction rs with
  | nil => simp [exactProduct]
  | cons r rs ih =>
    exact mul_nonneg (by positivity) ih

theorem recursiveDown_sound (P : ℕ) (hP : 0 < P)
    (rs : List (ℕ × ℕ)) (hr : ∀ r ∈ rs, 0 < r.2) :
    (recursiveDown P rs : ℝ)/P ≤ exactProduct rs := by
  have hp : (P : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hP)
  induction rs with
  | nil => simp [recursiveDown, exactProduct, hp]
  | cons r rs ih =>
    have hd := hr r (by simp)
    have ht : ∀ t ∈ rs, 0 < t.2 := by
      intro t ht
      exact hr t (by simp [ht])
    exact mulDown_bound P _ _ _ _ hP
      (ratioDown_sound P r.1 r.2 hP hd) (ih ht)

theorem recursiveUp_sound (P : ℕ) (hP : 0 < P)
    (rs : List (ℕ × ℕ)) (hr : ∀ r ∈ rs, 0 < r.2) :
    exactProduct rs ≤ (recursiveUp P rs : ℝ)/P := by
  have hp : (P : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hP)
  induction rs with
  | nil => simp [recursiveUp, exactProduct, hp]
  | cons r rs ih =>
    have hd := hr r (by simp)
    have ht : ∀ t ∈ rs, 0 < t.2 := by
      intro t ht
      exact hr t (by simp [ht])
    exact mulUp_bound P _ _ _ _ hP (by positivity)
      (exactProduct_nonneg rs)
      (ratioUp_sound P r.1 r.2 hP hd) (ih ht)

end CollatzDeltaOne.PotentialImprovement
