import EmporerAllDimensions.DimensionFractal.Spine.Order

/-!
# Intersecting geometric images introduces extra segments

A closed grid allows two addresses at an interior ternary endpoint.
The geometric intersection satisfies a recursion with two additional
segments. The entrywise coefficient product requires a common address.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

def overlap : Set (ℝ × ℝ) := shape P ∩ shape D

/-- Two closed segments on the boundary of the central square. -/
def bars (x y : ℝ) : Prop :=
  (1 ≤ 3*x ∧ 3*x ≤ 2 ∧ 3*y = 1) ∨ (3*x = 2 ∧ 1 ≤ 3*y ∧ 3*y ≤ 2)

private theorem move_to_edge (i a : Fin 3) (u w : ℝ)
    (hu : 0 ≤ u ∧ u ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1)
    (h : (i.val : ℝ) + u = (a.val : ℝ) + w) (hne : i ≠ a) :
    u = 0 ∨ u = 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hs : i.val + 1 ≤ a.val := Nat.succ_le_of_lt hlt
    have hc : (i.val : ℝ) + 1 ≤ (a.val : ℝ) := by exact_mod_cast hs
    right
    linarith only [hc, h, hw.1, hu.2]
  · have hs : a.val + 1 ≤ i.val := Nat.succ_le_of_lt hgt
    have hc : (a.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hs
    left
    linarith only [hc, h, hw.2, hu.1]

private theorem P_split (i j : Fin 3) (h : P i.val j.val ≠ 0) :
    J i.val j.val = 1 ∨ (i.val = 1 ∧ j.val = 1) := by
  revert h
  fin_cases i <;> fin_cases j <;> decide

theorem bars_subset {x y : ℝ} (h : bars x y) : (x,y) ∈ overlap := by
  rcases h with ⟨hl, hr, hy⟩ | ⟨hx, hl, hr⟩
  · have hu : 0 ≤ 3*x-1 ∧ 3*x-1 ≤ 1 := by constructor <;> linarith
    constructor
    · apply (shape_step P x y).mpr
      exact ⟨1, 1, 3*x-1, 0, by decide,
        P_boundary _ _ hu (by norm_num) (Or.inr rfl),
        by norm_num <;> linarith, by norm_num <;> linarith⟩
    · apply (shape_step D x y).mpr
      exact ⟨1, 0, 3*x-1, 1, by decide,
        D_boundary _ _ hu (by norm_num) (Or.inr (Or.inr (Or.inr rfl))),
        by norm_num <;> linarith, by norm_num <;> linarith⟩
  · have hv : 0 ≤ 3*y-1 ∧ 3*y-1 ≤ 1 := by constructor <;> linarith
    constructor
    · apply (shape_step P x y).mpr
      exact ⟨1, 1, 1, 3*y-1, by decide,
        P_boundary _ _ (by norm_num) hv (Or.inl rfl),
        by norm_num <;> linarith, by norm_num <;> linarith⟩
    · apply (shape_step D x y).mpr
      exact ⟨2, 1, 0, 3*y-1, by decide,
        D_boundary _ _ (by norm_num) hv (Or.inl rfl),
        by norm_num <;> linarith, by norm_num <;> linarith⟩

/-- Same five contractions as the joint mask, with the two segments added. -/
theorem overlap_step (x y : ℝ) :
    (x,y) ∈ overlap ↔ bars x y ∨
      ∃ (i j : Fin 3) (u v : ℝ), J i.val j.val = 1 ∧ (u,v) ∈ overlap ∧
        3*x = (i.val : ℝ) + u ∧ 3*y = (j.val : ℝ) + v := by
  constructor
  · rintro ⟨hp, hd⟩
    obtain ⟨i, j, u, v, p, huv, hx, hy⟩ := (shape_step P x y).mp hp
    obtain ⟨a, b, w, z, d, hwz, hx', hy'⟩ := (shape_step D x y).mp hd
    by_cases same : i = a ∧ j = b
    · obtain ⟨ha, hb⟩ := same
      subst a
      subst b
      have eu : u = w := by linarith only [hx, hx']
      have ev : v = z := by linarith only [hy, hy']
      rw [← eu, ← ev] at hwz
      exact Or.inr ⟨i, j, u, v, (J_one_iff _ _).mpr ⟨p,d⟩, ⟨huv,hwz⟩, hx, hy⟩
    obtain ⟨hu, hv⟩ := shape_inside huv
    obtain ⟨hw, hz⟩ := shape_inside hwz
    have he : u = 0 ∨ u = 1 ∨ v = 0 ∨ v = 1 := by
      by_cases eq : i = a
      · have ne : j ≠ b := fun e => same ⟨eq,e⟩
        exact Or.inr (Or.inr (move_to_edge j b v z hv hz (hy.symm.trans hy') ne))
      · rcases move_to_edge i a u w hu hw (hx.symm.trans hx') eq with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rcases P_split i j p with hj | ⟨hi,hj⟩
    · exact Or.inr ⟨i, j, u, v, hj, ⟨huv,D_boundary u v hu hv he⟩, hx, hy⟩
    · left
      rw [hi, Nat.cast_one] at hx
      rw [hj, Nat.cast_one] at hy
      have ho := P_order huv
      have hvu : v = 0 ∨ u = 1 := by
        rcases he with e | e | e | e
        · left; linarith only [ho, e, hv.1]
        · exact Or.inr e
        · exact Or.inl e
        · right; linarith only [ho, e, hu.2]
      rcases hvu with e | e
      · left
        exact ⟨by linarith only [hx, hu.1], by linarith only [hx, hu.2],
          by linarith only [hy,e]⟩
      · right
        exact ⟨by linarith only [hx,e], by linarith only [hy, hv.1],
          by linarith only [hy, hv.2]⟩
  · rintro (hb | ⟨i,j,u,v,hj,⟨hp,hd⟩,hx,hy⟩)
    · exact bars_subset hb
    · obtain ⟨p,d⟩ := (J_one_iff _ _).mp hj
      exact ⟨(shape_step P x y).mpr ⟨i,j,u,v,p,hp,hx,hy⟩,
        (shape_step D x y).mpr ⟨i,j,u,v,d,hd,hx,hy⟩⟩

theorem strict_example : ((1/2:ℝ), (1/3:ℝ)) ∈ overlap ∧
    ((1/2:ℝ), (1/3:ℝ)) ∉ carpet := by
  refine ⟨bars_subset (Or.inl (by norm_num)), fun h => no_bar h (Or.inl (by norm_num))⟩

end EmporerAllDimensions.DimensionFractal

end
