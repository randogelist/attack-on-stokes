import ForwardTPC.RemainderGap.Spine.Criterion
import ForwardTPC.Spine.Energy

/-!
# How the older arithmetic assumption supplies a fixed saving

The comparison is only used at cutoffs where the energy bound also holds.
The direct rational target carries no CX hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace AttackOnTPC.RHTPC

/-- A common sequence of cutoffs suffices. -/
def JointQuarterCutoffs : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    S X + (X:ℝ)^3 * R X ≤ (X:ℝ)^4 + B X / 2 ∧
    B X ≤ (X:ℝ)^4 / 4

theorem remainderGap_of_joint_quarter (h : JointQuarterCutoffs) : RemainderGap := by
  apply remainderGap_iff_saving.mpr
  refine ⟨3/64, by norm_num, ?_⟩
  intro N
  obtain ⟨X,hX,hm,hb⟩ := h (max N 1)
  obtain ⟨hN,h1⟩ := max_le_iff.mp hX
  have hp : (0:ℝ) < X := Nat.cast_pos.mpr h1
  have hr : R X ≤ (9/8 : ℝ) * (X:ℝ) := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 3)
    linarith only [hm,hb,S_nonneg X]
  refine ⟨X,hN,hr.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [twinSeries_lower]) hp.le

theorem joint_quarter_of_mixed (cx : CX_RH_TPC_MIXED_SIEVE) (h : SubquarticEnergy) :
    JointQuarterCutoffs := by
  unfold CX_RH_TPC_MIXED_SIEVE at cx
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cx.and (h (1/4) (by norm_num)))
  intro M
  obtain ⟨hc,hb⟩ := hN (max M N) (le_max_right _ _)
  exact ⟨max M N,le_max_left _ _,hc,by linarith only [hb]⟩

theorem rhRemainderGap_of_mixed (cx : CX_RH_TPC_MIXED_SIEVE)
    (hu : _root_.RiemannHypothesis → UpperIntegratedPsi) : RHRemainderGap :=
  fun hrh => remainderGap_of_joint_quarter
    (joint_quarter_of_mixed cx (subquartic_of_upper (hu hrh)))

end AttackOnTPC.RHTPC
end
