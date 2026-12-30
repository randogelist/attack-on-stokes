import CollatzDeltaOne.GoodPaths.Tail
import CollatzDeltaOne.Cylinder.Spine.Quantitative

/-! A single persistent residue class gives a lower bound from every
finite cut, with at least one cut of strictly positive weight. -/
namespace CollatzDeltaOne.Cylinder

open Filter Topology
set_option autoImplicit false

theorem persistent : ∃ q a : ℕ, Holds q a := by
  obtain ⟨q,a,_,h⟩ := GoodPaths.common_cell
  refine ⟨q,a,?_⟩
  intro y hy hr
  filter_upwards [eventually_ge_atTop q] with k hk
  have hd := h y hy hr (2*k) (by omega)
  have he : Inverse.atNode (2*k) y = GoodPaths.W (2*k) y := by
    simp only [Inverse.atNode, GoodPaths.W, GoodPaths.op, GoodPaths.fiber, mul_one]
  rw [he]
  exact hd.trans (GoodPaths.K_le _ _)

def Statement : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) ∧
    ∃ q a : ℕ, Holds q a ∧ (∃ s : ℕ, 0 < captured q a s) ∧
      ∀ s : ℕ, captured q a s ≤ 56 * drift * δ

theorem main : Statement := by
  obtain ⟨q,a,h⟩ := persistent
  obtain ⟨s,hs⟩ := captured_pos q a
  obtain ⟨A,ha,_,hu,ht⟩ := density_limit
  have hb (j : ℕ) := captured_bound h j ha
  have hp : 0 < A := by linarith only [hs,hb s]
  refine ⟨A/drift, div_pos hp drift_pos, hu, ht, q, a, h, ⟨s,hs⟩, ?_⟩
  intro j
  rw [mul_assoc, mul_comm drift (A/drift), div_mul_cancel₀ _ drift_pos.ne']
  linarith only [hb j]

theorem positive : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY := by
  obtain ⟨δ,hp,hu,ht,_⟩ := main
  exact ⟨δ,hp,hu,ht⟩

#print axioms CollatzDeltaOne.Cylinder.main
#print axioms CollatzDeltaOne.Cylinder.positive

end CollatzDeltaOne.Cylinder
