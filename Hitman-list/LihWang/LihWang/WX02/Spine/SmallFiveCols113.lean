import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c113 : genOK 113 = true := by decide +kernel
private theorem c114 : genOK 114 = true := by decide +kernel
private theorem c115 : genOK 115 = true := by decide +kernel
private theorem c116 : genOK 116 = true := by decide +kernel
private theorem c117 : genOK 117 = true := by decide +kernel
private theorem c118 : genOK 118 = true := by decide +kernel
private theorem c119 : genOK 119 = true := by decide +kernel
private theorem c120 : genOK 120 = true := by decide +kernel
private theorem c121 : genOK 121 = true := by decide +kernel
private theorem c122 : genOK 122 = true := by decide +kernel

theorem cols113 (j : ℕ) (hj : j < 10) : genOK (113+j) = true := by
  interval_cases j
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122

end LihWang.WX02.SmallReplay.Five
end
