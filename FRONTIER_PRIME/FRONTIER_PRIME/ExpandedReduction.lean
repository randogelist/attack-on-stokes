import FRONTIER_PRIME.ExpandedDistribution
import FRONTIER_PRIME.UniformChebotarev.Transfer

/-! E12 implies E13 fieldwise. For the tail alone, it suffices to obtain
the uniform prime-power estimate after the all-field hypothesis is fixed. -/
namespace FrontierPrime.Expanded
set_option autoImplicit false

theorem E12_UniformPsi_eq : E12_UniformPsi = FrontierPrime.UC.UniformPsi := by
  delta E12_UniformPsi
  delta psi errorSize
  rw [degreeK_eq, logDiscK_eq]
  delta localMass
  delta primesAbove inertiaDegree
  delta kFieldNumberField
  delta KField
  rw [definingPolynomial_eq] <;> rfl

/-- The same uniform constant in the prime-power estimate is used for
every admissible field before any field RH is supplied. -/
theorem E13_of_E12 (h12 : E12_UniformPsi) : E13_UniformChebotarev :=
  E13_UniformChebotarev_eq.mpr
    (FrontierPrime.UC.uniform_of_psi (E12_UniformPsi_eq.mp h12))

theorem E14_of_E12 (h12 : E12_UniformPsi) : E14_DistributionGoal :=
  E14_of_E13 (E13_of_E12 h12)

/-- The global hypothesis is fixed before the constant in this version. -/
theorem E12_prime_power_goal_of_uniform (h12 : E12_UniformPsi) : E12_PrimePowerGoal := by
  intro hCX
  obtain ⟨A, hA, hp⟩ := h12
  refine ⟨A, hA, ?_⟩
  intro m n hm he hn hs hc v hv
  exact hp m n hm he hn hs hc (@hCX (KField m n) _ (kFieldNumberField m n)) v hv

theorem E14_of_prime_power_goal (h12 : E12_PrimePowerGoal) : E14_DistributionGoal := by
  intro hCX
  obtain ⟨A, hA, hp⟩ := h12 hCX
  have hu : E12_UniformPsi := by
    refine ⟨A, hA, ?_⟩
    intro m n hm he hn hs hc _ v hv
    exact hp m n hm he hn hs hc v hv
  exact E14_of_E12 hu hCX

theorem E15_of_E12 (h12 : E12_UniformPsi) : CX_DedekindGRH → E15_RealTailStatement :=
  E15_of_distribution (E14_of_E12 h12)

theorem E16_of_E12 (h12 : E12_UniformPsi) : E16_RequestedStatements :=
  E16_of_distribution (E14_of_E12 h12)

theorem construction_of_distribution (h14 : E14_DistributionGoal) :
    FRONTIER_PRIME_CONSTRUCTION :=
  ⟨E01_closed, E04_closed, h14⟩

theorem FRONTIER_PRIME_FINAL_OF_E12 (h12 : E12_UniformPsi) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  final_of_distribution (E14_of_E12 h12)

theorem FRONTIER_PRIME_FINAL_OF_PRIME_POWER_GOAL (h12 : E12_PrimePowerGoal) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_CONSTRUCTION
    (construction_of_distribution (E14_of_prime_power_goal h12))

end FrontierPrime.Expanded
