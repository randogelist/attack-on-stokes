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

/-- Candidate conclusion with no remaining estimate or RH argument. -/
theorem partB : CX_this score :=
  partB_of_budget gaussianBudget_proof

end QQRHPrimeRootArithmetic.PartB

-- The scoped main target itself checks the fully qualified statement.
example : QQRHPrimeRootArithmetic.CX_this QQRHPrimeRootArithmetic.PartB.score :=
  QQRHPrimeRootArithmetic.PartB.partB

#check QQRHPrimeRootArithmetic.PartB.partB
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.jump14Infinite
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.gaussianBudget_proof
#print axioms RHRed.Box.cap
#print axioms QQRHPrimeRootArithmetic.PartB.lowHeightExclusion
#print axioms QQRHPrimeRootArithmetic.PartB.source_envelope
#print axioms QQRHPrimeRootArithmetic.PartB.wave_uniform
#print axioms QQRHPrimeRootArithmetic.PartB.reflectCap
#print axioms QQRHPrimeRootArithmetic.PartB.partB
