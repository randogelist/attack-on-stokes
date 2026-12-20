import QQRH_PartB.Spine.RawEndpoint
import QQRH_PartB.Spine.TermProof

/-! Part B at the frozen score. The remaining uniform analytic estimate
    is explicit. No replacement definition of the score is used. -/

namespace QQRHPrimeRootArithmetic.PartB

/-- This reduction uses only the eventual two-sample inequality. -/
theorem partB_of_raw (G : EventualRaw) : CX_this score :=
  partB_of_eventual termRounding G

end QQRHPrimeRootArithmetic.PartB

#check QQRHPrimeRootArithmetic.PartB.partB_of_raw
#print axioms QQRHPrimeRootArithmetic.PartB.jump14
#print axioms QQRHPrimeRootArithmetic.PartB.termRounding
#print axioms QQRHPrimeRootArithmetic.PartB.partB_of_raw
