import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c191 : genOK 191 = true := by decide +kernel
private theorem c192 : genOK 192 = true := by decide +kernel
private theorem c193 : genOK 193 = true := by decide +kernel
private theorem c194 : genOK 194 = true := by decide +kernel
private theorem c195 : genOK 195 = true := by decide +kernel
private theorem c196 : genOK 196 = true := by decide +kernel
private theorem c197 : genOK 197 = true := by decide +kernel
private theorem c198 : genOK 198 = true := by decide +kernel
private theorem c199 : genOK 199 = true := by decide +kernel
private theorem c200 : genOK 200 = true := by decide +kernel

theorem cols191 (j : ℕ) (hj : j < 10) : genOK (191+j) = true := by
  interval_cases j
  · exact c191
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200

end LihWang.WX02.SmallReplay.Six
end
