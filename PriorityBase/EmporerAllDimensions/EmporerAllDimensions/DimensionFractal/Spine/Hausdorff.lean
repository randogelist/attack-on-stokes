import EmporerAllDimensions.DimensionFractal.Spine.Descent
import Mathlib.Logic.Equiv.List
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Hausdorff dimension of the excess

Each finite address sends the two bars into a horizontal and a vertical
line. A countable union of these pairs of lines has dimension at most one.
The empty address retains a whole open interval in the excess.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

open MeasureTheory

private def horizontal (c t : ℝ) : ℝ × ℝ := (t, c)
private def vertical (c t : ℝ) : ℝ × ℝ := (c, t)

private theorem horizontal_isometry (c : ℝ) : Isometry (horizontal c) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact dist_prod_same_right

private theorem vertical_isometry (c : ℝ) : Isometry (vertical c) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  exact dist_prod_same_left

private theorem place_axes (w : List (Fin 5)) (p q : ℝ × ℝ) :
    (p.1 = q.1 → (place w p).1 = (place w q).1) ∧
    (p.2 = q.2 → (place w p).2 = (place w q).2) := by
  induction w with
  | nil => exact ⟨fun h => h, fun h => h⟩
  | cons i w ih =>
    constructor
    · intro h
      simp only [place, tile, ih.1 h]
    · intro h
      simp only [place, tile, ih.2 h]

private theorem copy_in_lines (w : List (Fin 5)) :
    place w '' openBars ⊆
      (horizontal (place w (2/3, 1/3)).2 '' Set.univ) ∪
      (vertical (place w (2/3, 1/3)).1 '' Set.univ) := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := hz
  rcases hp with ⟨_, _, hy⟩ | ⟨hx, _, _⟩
  · left
    refine ⟨(place w p).1, Set.mem_univ _, Prod.ext rfl ?_⟩
    apply (place_axes w (2/3, 1/3) p).2
    change (1 : ℝ) / 3 = p.2
    linarith only [hy]
  · right
    refine ⟨(place w p).2, Set.mem_univ _, Prod.ext ?_ rfl⟩
    apply (place_axes w (2/3, 1/3) p).1
    change (2 : ℝ) / 3 = p.1
    linarith only [hx]

private theorem copy_dimH_le (w : List (Fin 5)) :
    dimH (place w '' openBars) ≤ 1 := by
  simpa only [dimH_union, (horizontal_isometry (place w (2/3, 1/3)).2).dimH_image,
    (vertical_isometry (place w (2/3, 1/3)).1).dimH_image, Real.dimH_univ, max_self]
    using dimH_mono (copy_in_lines w)

private theorem interval_in_excess :
    horizontal (1/3) '' Set.Ioo (1/3) (2/3) ⊆ excess := by
  intro z hz
  obtain ⟨x, ⟨hl, hr⟩, rfl⟩ := hz
  have hp : horizontal (1/3) x ∈ openBars := by
    left
    change 1 < 3*x ∧ 3*x < 2 ∧ 3*((1 : ℝ)/3) = 1
    exact ⟨by linarith only [hl], by linarith only [hr], by norm_num⟩
  rw [excess_union]
  exact Set.mem_iUnion.mpr ⟨[], horizontal (1/3) x, hp, rfl⟩

private theorem excess_dimH_ge : 1 ≤ dimH excess := by
  have hi : (interior (Set.Ioo (1/3 : ℝ) (2/3))).Nonempty := by
    rw [isOpen_Ioo.interior_eq]
    exact ⟨1/2, by norm_num, by norm_num⟩
  have hd : dimH (horizontal (1/3) '' Set.Ioo (1/3) (2/3)) = 1 := by
    rw [(horizontal_isometry (1/3)).dimH_image, Real.dimH_of_nonempty_interior hi,
      Module.finrank_self, Nat.cast_one]
  exact hd.symm.trans_le (dimH_mono interval_in_excess)

/-- The extra points obtained by allowing independent addresses in the two
limit sets have Hausdorff dimension exactly one. -/
theorem excess_dimH : dimH excess = 1 := by
  refine le_antisymm ?_ excess_dimH_ge
  rw [excess_union, dimH_iUnion]
  exact iSup_le copy_dimH_le

end EmporerAllDimensions.DimensionFractal
end
