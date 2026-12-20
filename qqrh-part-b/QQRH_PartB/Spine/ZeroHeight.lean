import QQRH_PartB.Spine.EventualMass

namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box

theorem partB_without_XiMass (R : TermRounding) (G : PrimeGaussian) :
    CX_this score := by
  have hf := factor16_of_height R lowHeightExclusion G
  exact ⟨⟨jump14,jump14Infinite,⟨fun _ => reflectCap,fun _ => hf⟩⟩,hf⟩

end QQRHPrimeRootArithmetic.PartB
