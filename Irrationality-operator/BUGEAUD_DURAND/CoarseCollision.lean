import BUGEAUD_DURAND.CoarsePacking
import BUGEAUD_DURAND.WeightedFlowPrelean

/-! Native B-side fine-scale collision bound. Rational separation controls
all levels beyond the Farey threshold, leaving only early/intermediate
collision and the quantitative parent occupancy to be established. -/
namespace BugeaudDurand.CoarseCollision

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.CoarsePacking BugeaudDurand.WeightedFlow

noncomputable section

/-- At every separated intermediate depth, ordered collisions are
bounded linearly (rather than quadratically) in the parent mass. -/
theorem BD_fine_collision_linear {h k m Q c : ℕ} (hh : h ≤ k) (hk : k ≤ m)
    (w : Word h) (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^k) :
    collisionCount hh hk (hitMultiplicity Q c) w ≤
      (2*c+2)*prefixMass (hh.trans hk) (hitMultiplicity Q c) w := by
  classical
  unfold collisionCount
  calc
    _ ≤ ∑ v ∈ extensions hh w, (2*c+2)*prefixMass hk (hitMultiplicity Q c) v := by
      apply Finset.sum_le_sum
      intro v hv
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (BD_coarse_prefix_cap hk v hQ hscale)
    _ = _ := by
      rw [← Finset.mul_sum, ← BD_prefix_partition hh hk]

/-- Every level beyond the fixed separation depth admits the same
linear collision cap. -/
theorem BD_fine_collision_at {h b m Q c : ℕ} (hh : h ≤ b)
    (w : Word h) (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^b)
    {k : ℕ} (hbk : b ≤ k) (hkm : k ≤ m) :
    collisionAt (m := m) (hitMultiplicity Q c) w k ≤
      (2*c+2)*prefixMass ((hh.trans hbk).trans hkm) (hitMultiplicity Q c) w := by
  have hs : 8*(c+1)*Q^2 < 3^k :=
    hscale.trans_le (Nat.pow_le_pow_right (by norm_num) hbk)
  unfold collisionAt
  rw [dif_pos (hh.trans hbk),dif_pos hkm]
  exact BD_fine_collision_linear (hh.trans hbk) hkm w hQ hs

/-- Uniform local weighted tail estimate: the entire fine-scale
collision contribution is controlled by one parent mass and a
geometric weight sum. It does not assert a lower occupancy bound. -/
theorem BD_weighted_fine_tail {h b m Q c : ℕ} (hh : h ≤ b) (hb : b ≤ m)
    (w : Word h) (u : ℝ) (hQ : 0 < Q)
    (hscale : 8*(c+1)*Q^2 < 3^b) :
    (∑ k ∈ Finset.Icc b m, weight h k u *
        (collisionAt (m := m) (hitMultiplicity Q c) w k : ℝ)) ≤
      ((2*c+2:ℕ):ℝ) * (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ) *
        (∑ k ∈ Finset.Icc b m, weight h k u) := by
  classical
  calc
    _ ≤ ∑ k ∈ Finset.Icc b m, weight h k u *
        (((2*c+2:ℕ):ℝ) * (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
      apply mul_le_mul_of_nonneg_left _
        (Real.rpow_nonneg (by norm_num) _)
      have hs := BD_fine_collision_at hh w hQ hscale hl hu
      exact_mod_cast hs
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

#print axioms BD_fine_collision_linear
#print axioms BD_fine_collision_at
#print axioms BD_weighted_fine_tail

end
end BugeaudDurand.CoarseCollision
