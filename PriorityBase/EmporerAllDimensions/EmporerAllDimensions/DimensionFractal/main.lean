import EmporerAllDimensions.DimensionFractal.Spine.Transfer
import EmporerAllDimensions.DimensionFractal.Spine.Midpoint
import EmporerAllDimensions.DimensionFractal.Spine.Readout
import EmporerAllDimensions.DimensionFractal.Spine.Geometry
import EmporerAllDimensions.DimensionFractal.Spine.Spectrum
import EmporerAllDimensions.DimensionFractal.Spine.Overlap
import EmporerAllDimensions.DimensionFractal.Spine.Segments
import EmporerAllDimensions.DimensionFractal.Spine.Unique
import EmporerAllDimensions.DimensionFractal.Spine.Closed
import EmporerAllDimensions.DimensionFractal.Spine.Hausdorff
import EmporerAllDimensions.DimensionFractal.Spine.BoxSeries

/-!
# Emporer dimension fractal

Two integral coefficient rows are obtained by iterating the same shift
with different output bases. Their product in characteristic three gives
a binary filter. The limit set, its five similarities, the populations
of the finite grids and the recovery of row addresses are explicit.
-/

set_option autoImplicit false

namespace EmporerAllDimensions.DimensionFractal

open Transfer
open Filter MeasureTheory
open scoped Topology

/-- This product starts directly with the impulse and the two operators. -/
def operatorEntry (m n : ℕ) : ZMod 3 :=
  ((Q^[m]) impulse n : ZMod 3) *
    ((prefixSum^[m+1]) ((Q^[m]) impulse) n : ZMod 3)

theorem operator_eq (m n : ℕ) : operatorEntry m n = J m n := by
  rw [operatorEntry, P_row, D_row, J]

theorem operator_digit (a b : ℕ) (i j : Fin 3) :
    operatorEntry (3*a+i.val) (3*b+j.val) =
      if j.val = 0 ∨ i.val = 2 then operatorEntry a b else 0 := by
  rw [operator_eq, J_ternary, J_digit, operator_eq]
  split <;> simp [*]

theorem operator_carpet (x y : ℝ) :
    (x,y) ∈ carpet ↔ ∃ (a b : Fin 3) (u v : ℝ),
      operatorEntry a.val b.val = 1 ∧ (u,v) ∈ carpet ∧
      3*x = (a.val : ℝ) + u ∧ 3*y = (b.val : ℝ) + v := by
  simpa only [operator_eq] using (self_similar x y)

theorem midpoint_cells (r : ℕ) :
    fiber D r (mid r) = 2^r ∧ fiber J r (mid r) = 1 := by
  have hd : Digital D := D_ternary
  have hj : Digital J := J_ternary
  induction r with
  | zero => exact ⟨fiber_zero D 0 (by decide), fiber_zero J 0 (by decide)⟩
  | succ r ih =>
    have d : fiber D (r+1) (mid (r+1)) = weight D 1 * fiber D r (mid r) :=
      hd.fiber_step r (mid r) 1
    have j : fiber J (r+1) (mid (r+1)) = weight J 1 * fiber J r (mid r) :=
      hj.fiber_step r (mid r) 1
    rw [d, j, ih.1, ih.2, show weight D 1 = 2 by decide,
      show weight J 1 = 1 by decide, one_mul, pow_succ']
    exact ⟨rfl, rfl⟩

/-- Common symbolic addresses give a proper subset of the intersection
of the two closed images. -/
theorem strict_inclusion : carpet ⊂ overlap := by
  constructor
  · rintro ⟨x,y⟩ h
    exact ⟨carpet_to_P h, carpet_to_D h⟩
  · intro h
    exact strict_example.2 (h strict_example.1)

/-- Finite-scale endpoint using the actual joint transfer entry. -/
theorem main (r : ℕ) :
    (∀ m n, operatorEntry m n = 0 ∨ operatorEntry m n = 1) ∧
    cells operatorEntry r = 5^r ∧ cells D r = 8^r ∧ cells P r = 6^r ∧
    (fiber D r (mid r) = 2^r ∧ fiber J r (mid r) = 1) ∧
    (∀ a b, a < 3^r → b < 3^r → (∀ k < r, probePair a k = probePair b k) → a = b) := by
  have hop : operatorEntry = J := funext fun a => funext (operator_eq a)
  rw [hop]
  exact ⟨J_binary, J_cells r, D_cells r, P_cells r, midpoint_cells r, probes_determine r⟩

/-- The excess of the two closed images over the common-address set.
All grid counts are obtained from points of the real set by taking floors. -/
theorem excess_main :
    excess = (⋃ w : List (Fin 5), place w '' openBars) ∧
    Pairwise (fun w v : List (Fin 5) => Disjoint (place w '' openBars) (place v '' openBars)) ∧
    closure excess = overlap ∧
    dimH excess = 1 ∧
    (∀ r : ℕ, 4 * boxCount r + 4 * 3^r = 7 * 5^r + 1) ∧
    Tendsto (fun r : ℕ => Real.log (boxCount r : ℝ) / Real.log ((3:ℝ)^r))
      atTop (𝓝 (Real.log 5 / Real.log 3)) := by
  exact ⟨excess_union, disjoint_copies, closure_excess, excess_dimH, boxCount_exact,
    excess_box_limit⟩

end EmporerAllDimensions.DimensionFractal
