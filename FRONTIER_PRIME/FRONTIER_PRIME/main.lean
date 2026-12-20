import FRONTIER_PRIME.Depth
import FRONTIER_PRIME.Spine.DiagonalRows
import FRONTIER_PRIME.Spine.RealTail

/-! Two precise targets and their current proof requirements.
The three construction inputs remain explicit in every relevant theorem. -/
namespace FrontierPrime

/-- Desired endpoint. Only the second conjunct uses a conjecture. -/
def RequestedStatements : Prop :=
  DepthStatement ∧ (CX_DedekindGRH → RealTailStatement)

/-- The smaller family suffices for the split-prime step. -/
theorem FRONTIER_PRIME_KUMMER (weights : SplitWeights)
    (chebotarev : EffectiveSplitting) (hx : KummerLaw) : RealTailStatement :=
  real_tail_of_nat (exceptional_of_progressions weights (progressions_of_uniform (chebotarev hx)))

/-- The project-wide all-field Dedekind GRH supplies the restricted line law. -/
theorem FRONTIER_PRIME_CX (weights : SplitWeights)
    (chebotarev : EffectiveSplitting) (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_KUMMER weights chebotarev (kummer_of_dedekind hGRH)

/-- Assembly with all three outstanding proof obligations exposed. -/
theorem FRONTIER_PRIME (three : TripleWeights) (one : SplitWeights)
    (analytic : EffectiveSplitting) : RequestedStatements :=
  ⟨FRONTIER_PRIME_DEPTH three, FRONTIER_PRIME_CX one analytic⟩

/-- Alternative route to the two requested conclusions from explicit Gram data. -/
theorem FRONTIER_PRIME_OF_DIAGONALS (three : TripleDiagonalData)
    (one : SplitDiagonalData) (analytic : EffectiveSplitting) : RequestedStatements :=
  FRONTIER_PRIME (triple_weights_of_diagonal three) (split_weights_of_diagonal one) analytic

end FrontierPrime
