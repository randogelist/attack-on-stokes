import CollatzDeltaOne.GoodPaths.Continuity
import CollatzDeltaOne.GoodPaths.Node
import CollatzDeltaOne.Prefix

/-! The pivot orbit of 5 meets every ternary class and stays above
the two exceptional starts 1 and 2. Thus one inverse layer suffices. -/

namespace CollatzDeltaOne.GoodPaths
open CollatzAP Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem cell_node (t a : ℕ) :
    ∃ s y : ℕ, y ∈ Inverse.layer s ∧ y % (3^t) = a % (3^t) := by
  obtain ⟨k,_,hr⟩ := CollatzDensity.bounded_pivot_residue t a 5
  have hp := pivot_ge k 5
  have hm : Meets (pivot k 5) 1 :=
    meets_trans (meets_symm (pivot_meets k 5 (by decide)))
      (show Meets 5 1 from ⟨4,0,by decide⟩)
  have hh : CollatzDensity.Predecessor 1 (pivot k 5) :=
    ⟨by omega, (CollatzDensity.terminates_iff_ordinary _).mp
      ((terminates_iff_meets_one _).mpr hm)⟩
  rcases (Inverse.mem_success_iff _).mp hh with h | h | ⟨s,hs⟩
  · omega
  · omega
  · exact ⟨s,pivot k 5,hs,hr⟩

private theorem keep_node {s y : ℕ} (hy : y ∈ Inverse.layer s) (u : ℕ)
    (hd : 1/14 ≤ D u y) :
    Inverse.factor s y * (1/14) ≤ Inverse.weight (s+u) :=
  weight_from_bounds hy le_rfl (hd.trans (K_le u y)) (by norm_num)

theorem positive_of_cell (h : ∃ t a : ℕ, 0 < a ∧
    ∀ y : ℕ, 0 < y → y % (3^t) = a % (3^t) →
      ∀ u : ℕ, t ≤ u → 1/14 ≤ D u y) :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨t,a,_,hc⟩ := h
  obtain ⟨s,y,hy,hr⟩ := cell_node t a
  have hd := hc y (Inverse.layer_positive hy) hr
  obtain ⟨A,hA,_,hu,ht⟩ := density_limit
  have hl : Inverse.factor s y * (1/14) ≤ 4 * A := by
    apply Inverse.lower_of_frequent hA
    intro ε he
    refine frequently_atTop.2 ?_
    intro N
    exact ⟨s+(t+N), by omega, (sub_le_self _ he.le).trans
      (keep_node hy (t+N) (hd _ (by omega)))⟩
  have hp : 0 < Inverse.factor s y * (1/14) := by
    unfold Inverse.factor
    positivity
  have ha : 0 < A := by linarith only [hp,hl]
  exact ⟨A / drift, div_pos ha drift_pos, hu, ht⟩

end
end CollatzDeltaOne.GoodPaths
