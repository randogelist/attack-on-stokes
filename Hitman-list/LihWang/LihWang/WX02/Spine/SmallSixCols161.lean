import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c161 : genOK 161 = true := by decide +kernel
private theorem c162 : genOK 162 = true := by decide +kernel
private theorem c163 : genOK 163 = true := by decide +kernel
private theorem c164 : genOK 164 = true := by decide +kernel
private theorem c165 : genOK 165 = true := by decide +kernel
private theorem c166 : genOK 166 = true := by decide +kernel
private theorem c167 : genOK 167 = true := by decide +kernel
private theorem c168 : genOK 168 = true := by decide +kernel
private theorem c169 : genOK 169 = true := by decide +kernel
private theorem c170 : genOK 170 = true := by decide +kernel

theorem cols161 (j : ℕ) (hj : j < 10) : genOK (161+j) = true := by
  interval_cases j
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170

end LihWang.WX02.SmallReplay.Six
end
