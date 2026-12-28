import ProjectEndpointClosure
import GenericJointLimits

set_option autoImplicit false
set_option maxHeartbeats 8000000

noncomputable section
open Filter
open scoped Topology

namespace AdaptiveEndpoint

/-- Agreed weak condition: only the difference of the two literal endpoint
certificates has joint lower limit zero. This is not individual vanishing. -/
def WeakProjectEndpointNull : Prop :=
  EndpointLimitTools.jointLiminf
    (fun X k => |stoppedEpsilon X k - adaptiveEpsilon X k|) = 0

/-- Stronger than the adopted weak condition: the comparison difference
has a full joint zero limit with both indices tending to infinity. -/
theorem endpoint_difference_joint_tendsto_zero :
    Tendsto (fun p : ℕ × ℕ => |stoppedEpsilon p.1 p.2 - adaptiveEpsilon p.1 p.2|)
      atTop (𝓝 0) := by
  obtain ⟨K, _, hb⟩ := epsilon_eventual_abs_comparison
  exact EndpointLimitTools.joint_tendsto_zero_of_inv_bound _
    (fun _ _ => abs_nonneg _) ⟨13, K, hb⟩

theorem weak_project_endpoint_null : WeakProjectEndpointNull :=
  endpoint_difference_joint_tendsto_zero.liminf_eq

/-- Explicit upper boundedness excludes the exceptional unbounded case of
real-valued Filter.liminf. This bound is derived from the actual certificate. -/
theorem adaptive_epsilon_joint_bounded :
    IsBoundedUnder (· ≤ ·) atTop
      (fun p : ℕ × ℕ => adaptiveEpsilon p.1 p.2) := by
  apply isBoundedUnder_of_eventually_le (a := 10)
  exact eventually_atTop.mpr ⟨(1, 0), fun p hp =>
    adaptiveEpsilon_le_ten _ _ (lt_of_lt_of_le Nat.zero_lt_one hp.1)⟩

theorem project_endpoint_null_iff_cofinal :
    ProjectEndpointNull ↔
      ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X k : ℕ,
        N ≤ X ∧ N ≤ k ∧ adaptiveEpsilon X k < ε := by
  exact (EndpointLimitTools.cofinalSmall_iff_nullSubsequence adaptiveEpsilon
    (fun _ _ => endpointEpsilon_nonneg _ _ _ _)).symm

/-- The strong project input is exactly individual joint liminf zero.
This theorem is an equivalence, not a proof that the liminf vanishes. -/
theorem project_endpoint_null_iff_liminf :
    ProjectEndpointNull ↔
      Filter.liminf (fun p : ℕ × ℕ => adaptiveEpsilon p.1 p.2) atTop = 0 := by
  exact (EndpointLimitTools.jointLiminf_eq_zero_iff_nullSubsequence adaptiveEpsilon
    (fun _ _ => endpointEpsilon_nonneg _ _ _ _) adaptive_epsilon_joint_bounded).symm

/-- Conditional closure stated directly with the agreed individual liminf
hypothesis. The proved weak difference condition introduces no new premise. -/
theorem collatz_of_mazur_and_project_liminf
    (mazur : ConditionalClosure.MazurInput)
    (project : Filter.liminf (fun p : ℕ × ℕ => adaptiveEpsilon p.1 p.2) atTop = 0) :
    CollatzDensity.OrdinaryCollatz :=
  collatz_of_mazur_and_project_endpoint_null mazur
    (project_endpoint_null_iff_liminf.mpr project)

theorem weak_limit_and_conditional_closure :
    WeakProjectEndpointNull ∧
      (ConditionalClosure.MazurInput → ProjectEndpointNull → CollatzDensity.OrdinaryCollatz) :=
  ⟨weak_project_endpoint_null, collatz_of_mazur_and_project_endpoint_null⟩

end AdaptiveEndpoint
