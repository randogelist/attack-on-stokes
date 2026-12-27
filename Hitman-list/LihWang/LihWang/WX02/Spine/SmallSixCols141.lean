import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c141 : genOK 141 = true := by decide +kernel
private theorem c142 : genOK 142 = true := by decide +kernel
private theorem c143 : genOK 143 = true := by decide +kernel
private theorem c144 : genOK 144 = true := by decide +kernel
private theorem c145 : genOK 145 = true := by decide +kernel
private theorem c146 : genOK 146 = true := by decide +kernel
private theorem c147 : genOK 147 = true := by decide +kernel
private theorem c148 : genOK 148 = true := by decide +kernel
private theorem c149 : genOK 149 = true := by decide +kernel
private theorem c150 : genOK 150 = true := by decide +kernel

theorem cols141 (j : ℕ) (hj : j < 10) : genOK (141+j) = true := by
  interval_cases j
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150

end LihWang.WX02.SmallReplay.Six
end
