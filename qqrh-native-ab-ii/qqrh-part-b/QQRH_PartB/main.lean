import QQRH_PartB.Spine.Budget
import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.RawEndpoint
import QQRH_PartB.Spine.TermProof

/-! Part B at the frozen endpoint and the actual §04 score. -/

set_option autoImplicit false
namespace QQRHPrimeRootArithmetic.PartB

theorem partB_of_raw (G : EventualRaw) : CX_this score :=
  partB_of_eventual termRounding G

theorem partB_of_budget (B : GaussianBudget) : CX_this score :=
  partB_of_raw (eventualRaw_of_budget B)

/-- The two intermediate conclusions can be audited without the reflection step. -/
theorem partB_score_tail : ∃ m₀ : ℕ, ∀ m ≥ m₀, score m = 0 :=
  score_eventually_zero termRounding (eventualRaw_of_budget gaussianBudget_proof)

theorem partB_factor16 : PrimeRootFactor16 score :=
  factor16_of_eventual termRounding (eventualRaw_of_budget gaussianBudget_proof)

/-- Candidate conclusion with no remaining estimate or RH argument. -/
theorem partB : CX_this score :=
  partB_of_budget gaussianBudget_proof

end QQRHPrimeRootArithmetic.PartB
