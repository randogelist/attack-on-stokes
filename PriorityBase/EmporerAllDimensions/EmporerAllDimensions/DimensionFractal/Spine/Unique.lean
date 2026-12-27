import EmporerAllDimensions.DimensionFractal.Spine.Descent
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Uniqueness and scale of the open-bar copies

Every nonempty address places its remaining point strictly inside a
first-level square. The open bars lie on first-level grid lines. This
distinction detects the end of the word even for words of unequal length.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

private theorem interior_tile_not_bar (i : Fin 5) {p : ℝ × ℝ}
    (hp : interiorPoint p) : tile i p ∉ openBars := by
  obtain ⟨hl, hr, hb, ht⟩ := hp
  obtain ⟨hx, hy⟩ := (tile_eq _ i p).mp rfl
  rintro (⟨_, _, he⟩ | ⟨he, _, _⟩)
  · have hd : (dy i).val = 0 ∨ (dy i).val = 1 ∨ (dy i).val = 2 := by omega
    rcases hd with hd | hd | hd <;> rw [hd] at hy <;> norm_num at hy <;>
      linarith only [hy, he, hb, ht]
  · have hd : (dx i).val = 0 ∨ (dx i).val = 1 ∨ (dx i).val = 2 := by omega
    rcases hd with hd | hd | hd <;> rw [hd] at hx <;> norm_num at hx <;>
      linarith only [hx, he, hl, hr]

/-- Equality of two excess points determines both the word and the
original point on the open bars. -/
theorem unique_excess_address {w v : List (Fin 5)} {p q : ℝ × ℝ}
    (hp : p ∈ openBars) (hq : q ∈ openBars) (h : place w p = place v q) :
    w = v ∧ p = q := by
  induction w generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨rfl, h⟩
    | cons j v =>
      change p = tile j (place v q) at h
      rw [h] at hp
      exact False.elim (interior_tile_not_bar j (copy_excess v hq).2 hp)
  | cons i w ih =>
    cases v with
    | nil =>
      change tile i (place w p) = q at h
      rw [← h] at hq
      exact False.elim (interior_tile_not_bar i (copy_excess w hp).2 hq)
    | cons j v =>
      change tile i (place w p) = tile j (place v q) at h
      obtain ⟨hl, hr, hb, ht⟩ := (copy_excess v hq).2
      obtain ⟨hij, htail⟩ := tile_forced (i := i) (j := j) (q := place v q)
        (copy_excess w hp).2 ⟨⟨hl.le, hr.le⟩, ⟨hb.le, ht.le⟩⟩ h
      obtain ⟨hwv, hpq⟩ := ih (v := v) htail
      exact ⟨congrArg₂ List.cons hij hwv, hpq⟩

/-- Different finite words give disjoint copies, including at different depths. -/
theorem disjoint_copies :
    Pairwise (fun w v : List (Fin 5) => Disjoint (place w '' openBars) (place v '' openBars)) := by
  intro w v hwv
  apply Set.disjoint_left.mpr
  rintro z ⟨p, hp, he⟩ ⟨q, hq, hf⟩
  exact hwv (unique_excess_address hp hq (he.trans hf.symm)).1

private theorem offset_dist (a x y : ℝ) :
    |(a + x)/3 - (a + y)/3| = |x - y| * (1/3 : ℝ) := by
  rw [show (a + x)/3 - (a + y)/3 = (x - y) * (1/3) by ring, abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ 1/3 by norm_num)]

private theorem tile_dist (i : Fin 5) (p q : ℝ × ℝ) :
    dist (tile i p) (tile i q) = dist p q * (1/3 : ℝ) := by
  simp only [Prod.dist_eq, Real.dist_eq, tile, offset_dist]
  have h₃ : (0:ℝ) ≤ 1/3 := by norm_num
  rcases le_total (|p.1 - q.1|) (|p.2 - q.2|) with h | h
  · rw [max_eq_right (mul_le_mul_of_nonneg_right h h₃), max_eq_right h]
  · rw [max_eq_left (mul_le_mul_of_nonneg_right h h₃), max_eq_left h]

/-- In the product metric every finite word is an exact similarity. -/
theorem place_dist (w : List (Fin 5)) (p q : ℝ × ℝ) :
    dist (place w p) (place w q) = dist p q * (1/3 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [place]
  | cons i w ih =>
    simp only [place, tile_dist, ih, List.length_cons, pow_succ, mul_assoc]

end EmporerAllDimensions.DimensionFractal
