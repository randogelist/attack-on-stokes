import QQRH_PartB.Spine.AbelReduction
import QQRH_PartB.Spine.TermProof

/-! Part B at the frozen score. The remaining uniform analytic estimate
    is explicit. No replacement definition of the score is used. -/

namespace QQRHPrimeRootArithmetic.PartB

/-- This reduction uses only the eventual two-sample inequality. -/
theorem partB_of_raw (G : EventualRaw) : CX_this score :=
  partB_of_eventual termRounding G

/-- The outstanding estimate is formulated solely using real Gaussian integrals. -/
theorem partB_of_budget (B : GaussianBudget) : CX_this score :=
  partB_of_raw (eventualRaw_of_budget B)

end QQRHPrimeRootArithmetic.PartB

#check QQRHPrimeRootArithmetic.PartB.partB_of_raw
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.partB_of_raw

#check QQRHPrimeRootArithmetic.PartB.partB_of_budget
#print axioms QQRHPrimeRootArithmetic.PartB.partB_of_budget
