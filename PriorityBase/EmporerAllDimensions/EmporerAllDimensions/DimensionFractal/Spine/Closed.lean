import EmporerAllDimensions.DimensionFractal.Spine.Copies
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Closure of the additional points of the geometric intersection

Two sequences of points of the unit interval record all the tails.
At each step the permitted pairs of digits give a finite union of closed
conditions on those sequences. The closed limit shapes are images of
compact spaces. For density, the same point of the first open segment
can be placed in any successively chosen copy of the joint carpet.
-/

set_option autoImplicit false
noncomputable section

namespace EmporerAllDimensions.DimensionFractal

private abbrev Track := ℕ → Set.Icc (0 : ℝ) 1
private abbrev Tracks := Track × Track
private abbrev DigitPair (F : Array3) :=
  {d : Fin 3 × Fin 3 // F d.1.val d.2.val ≠ 0}

private def tx (k : ℕ) (u : Tracks) : ℝ := (u.1 k).val
private def ty (k : ℕ) (u : Tracks) : ℝ := (u.2 k).val

private theorem continuous_tx (k : ℕ) : Continuous (tx k) := by
  have h : Continuous (fun v : Track => v k) := continuous_apply k
  exact continuous_subtype_val.comp (h.comp continuous_fst)

private theorem continuous_ty (k : ℕ) : Continuous (ty k) := by
  have h : Continuous (fun v : Track => v k) := continuous_apply k
  exact continuous_subtype_val.comp (h.comp continuous_snd)

private def digitStep (F : Array3) (k : ℕ) (d : DigitPair F) : Set Tracks :=
  {u | 3 * tx k u = (d.val.1.val : ℝ) + tx (k + 1) u} ∩
  {u | 3 * ty k u = (d.val.2.val : ℝ) + ty (k + 1) u}

private def paths (F : Array3) : Set Tracks :=
  ⋂ k : ℕ, ⋃ d : DigitPair F, digitStep F k d

private theorem paths_closed (F : Array3) : IsClosed (paths F) := by
  unfold paths
  refine isClosed_iInter fun k => isClosed_iUnion_of_finite fun d => ?_
  unfold digitStep
  apply IsClosed.inter
  · apply isClosed_eq
    · exact continuous_const.mul (continuous_tx k)
    · exact continuous_const.add (continuous_tx (k + 1))
  · apply isClosed_eq
    · exact continuous_const.mul (continuous_ty k)
    · exact continuous_const.add (continuous_ty (k + 1))

private def startPoint (u : Tracks) : ℝ × ℝ := (tx 0 u, ty 0 u)

private theorem shape_image (F : Array3) : shape F = startPoint '' paths F := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨i, j, X, Y, hx, hy, hi, hj, hd⟩
    let u : Tracks :=
      (fun k => ⟨X k, (hi k).1, (hi k).2.1⟩,
       fun k => ⟨Y k, (hj k).1, (hj k).2.1⟩)
    refine ⟨u, ?_, Prod.ext hx hy⟩
    unfold paths
    refine Set.mem_iInter.mpr fun k => Set.mem_iUnion.mpr ?_
    exact ⟨⟨(i k, j k), hd k⟩, (hi k).2.2, (hj k).2.2⟩
  · rintro ⟨u, hu, rfl⟩
    unfold paths at hu
    have hex (k : ℕ) : ∃ d : DigitPair F, u ∈ digitStep F k d :=
      Set.mem_iUnion.mp (Set.mem_iInter.mp hu k)
    let d (k : ℕ) := Classical.choose (hex k)
    have hd (k : ℕ) : u ∈ digitStep F k (d k) := Classical.choose_spec (hex k)
    refine ⟨fun k => (d k).val.1, fun k => (d k).val.2,
      fun k => tx k u, fun k => ty k u, rfl, rfl, ?_, ?_, fun k => (d k).property⟩
    · intro k
      exact ⟨(u.1 k).property.1, (u.1 k).property.2, (hd k).1⟩
    · intro k
      exact ⟨(u.2 k).property.1, (u.2 k).property.2, (hd k).2⟩

/-- Compactness holds for every ternary digit mask, including an empty mask. -/
theorem shape_compact (F : Array3) : IsCompact (shape F) := by
  rw [shape_image]
  have hc : Continuous startPoint := (continuous_tx 0).prodMk (continuous_ty 0)
  exact (paths_closed F).isCompact.image hc

theorem shape_closed (F : Array3) : IsClosed (shape F) :=
  (shape_compact F).isClosed

theorem overlap_closed : IsClosed overlap :=
  (shape_closed P).inter (shape_closed D)

private theorem tile_bound (i : Fin 5) {p q : ℝ × ℝ} {a : ℝ} (h : dist p q ≤ a) :
    dist (tile i p) (tile i q) ≤ a * (1 / 3) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h
  obtain ⟨hx, hy⟩ := max_le_iff.mp h
  obtain ⟨xl, xu⟩ := abs_le.mp hx
  obtain ⟨yl, yu⟩ := abs_le.mp hy
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  dsimp only [tile]
  apply max_le
  · apply abs_le.mpr
    constructor <;> linarith only [xl, xu]
  · apply abs_le.mpr
    constructor <;> linarith only [yl, yu]

/-- A fixed interior point of the horizontal bar suffices at every resolution. -/
theorem carpet_bar_approx (r : ℕ) (p : ℝ × ℝ) (hp : p ∈ carpet) :
    ∃ w : List (Fin 5), dist p (place w (1/2, 1/3)) ≤ (1/3 : ℝ) ^ r := by
  induction r generalizing p with
  | zero =>
    rcases p with ⟨x, y⟩
    obtain ⟨⟨xl, xu⟩, ⟨yl, yu⟩⟩ := inside hp
    refine ⟨[], ?_⟩
    rw [place, Prod.dist_eq, Real.dist_eq, Real.dist_eq, pow_zero]
    change max (|x - 1/2|) (|y - 1/3|) ≤ (1 : ℝ)
    apply max_le
    · apply abs_le.mpr
      constructor <;> linarith only [xl, xu]
    · apply abs_le.mpr
      constructor <;> linarith only [yl, yu]
  | succ r ih =>
    obtain ⟨i, q, hq, rfl⟩ := (carpet_step p).mp hp
    obtain ⟨w, hw⟩ := ih q hq
    refine ⟨i :: w, ?_⟩
    rw [place, pow_succ]
    exact tile_bound i hw

theorem carpet_subset_closure_excess : carpet ⊆ closure excess := by
  intro p hp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (show (1/3 : ℝ) < 1 by norm_num)
  obtain ⟨w, hw⟩ := carpet_bar_approx r p hp
  have hb : ((1/2 : ℝ), (1/3 : ℝ)) ∈ openBars := by
    left
    norm_num
  exact ⟨_, (copy_excess w hb).1, lt_of_le_of_lt hw hr⟩

/-- Every point of the geometric intersection is a limit of points outside
the common-address carpet and still in the intersection. -/
theorem closure_excess : closure excess = overlap := by
  apply Set.Subset.antisymm
  · have hsub : excess ⊆ overlap := fun _ h => h.1
    exact closure_minimal hsub overlap_closed
  · intro p hp
    by_cases h : p ∈ carpet
    · exact carpet_subset_closure_excess h
    · exact subset_closure (show p ∈ excess from ⟨hp, h⟩)

end EmporerAllDimensions.DimensionFractal

end
