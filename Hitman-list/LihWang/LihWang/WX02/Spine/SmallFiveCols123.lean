import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c123 : genOK 123 = true := by decide +kernel
private theorem c124 : genOK 124 = true := by decide +kernel
private theorem c125 : genOK 125 = true := by decide +kernel
private theorem c126 : genOK 126 = true := by decide +kernel
private theorem c127 : genOK 127 = true := by decide +kernel
private theorem c128 : genOK 128 = true := by decide +kernel
private theorem c129 : genOK 129 = true := by decide +kernel
private theorem c130 : genOK 130 = true := by decide +kernel

theorem cols123 (j : ℕ) (hj : j < 8) : genOK (123+j) = true := by
  interval_cases j
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130

end LihWang.WX02.SmallReplay.Five
end
