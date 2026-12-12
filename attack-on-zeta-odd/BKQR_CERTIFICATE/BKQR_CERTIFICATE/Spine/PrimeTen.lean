import BKQR_CERTIFICATE.Spine.Lucas
import BKQR_CERTIFICATE.Spine.Compact

namespace BKQ.Certificate

theorem primeTen_verified : PrimeTen := by
  intro i
  fin_cases i
  · exact ⟨Lucas.left0, Lucas.right0⟩
  · exact ⟨Lucas.left1, Lucas.right1⟩
  · exact ⟨Lucas.left2, Lucas.right2⟩
  · exact ⟨Lucas.left3, Lucas.right3⟩
  · exact ⟨Lucas.left4, Lucas.right4⟩

end BKQ.Certificate
