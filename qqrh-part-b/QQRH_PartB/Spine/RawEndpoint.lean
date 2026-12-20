import QQRH_PartB.Spine.Cap
import QQRH_PartB.Spine.Jump
import QQRH_PartB.Spine.Factor

namespace QQRHPrimeRootArithmetic.PartB

theorem partB_of_eventual (R : TermRounding) (G : EventualRaw) : CX_this score := by
  have hf := factor16_of_eventual R G
  exact ⟨⟨jump14, jump14Infinite, ⟨fun _ => reflectCap, fun _ => hf⟩⟩, hf⟩

end QQRHPrimeRootArithmetic.PartB
