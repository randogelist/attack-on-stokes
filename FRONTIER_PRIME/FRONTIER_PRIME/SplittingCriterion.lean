import FRONTIER_PRIME.SplittingCriterion.Criterion
import FRONTIER_PRIME.EffectiveSplitting

/-! The field criterion is independent of the analytic estimate. -/

namespace FrontierPrime
open ES
set_option autoImplicit false

theorem FRONTIER_PRIME_SPLITTING_CRITERION : SplittingCriterion :=
  SC.criterion

/-- Count a progression directly by the rational primes that split
completely in the canonical field. Only coprimality is needed to combine
the two divisibility tests. -/
theorem FRONTIER_PRIME_PROGRESSION_AS_SPLIT {X m n : ℕ}
    (hX : 1 ≤ X) (hm : 2 ≤ m) (hn : 1 ≤ n) (hnx : n ≤ X) (hc : Nat.Coprime n m) :
    progressionCount X m n =
      windowCount fullySplit m n (m * X + 1) (m * (2 * X) + 1) := by
  classical
  rw [progression_split_count hX hm hn hnx hc]
  obtain ⟨hmx,hnx',_⟩ := window_start hX hm hnx
  have he : (primeWindow X m).filter (splitTest m n) =
      (primeWindow X m).filter (fullySplit m n) := by
    ext q
    simp only [Finset.mem_filter]
    refine and_congr_right fun h => ?_
    have hq := (Finset.mem_Ioc.mp h).1
    exact SC.split_iff_fullySplit hm hn (hmx.trans_lt hq) (hnx'.trans_lt hq)
  exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) he

theorem FRONTIER_PRIME_OF_FIELD_BOUNDS (arith : FieldBounds)
    (count : UniformChebotarev) : RequestedStatements :=
  FRONTIER_PRIME_OF_CHEBOTAREV arith FRONTIER_PRIME_SPLITTING_CRITERION count

end FrontierPrime
