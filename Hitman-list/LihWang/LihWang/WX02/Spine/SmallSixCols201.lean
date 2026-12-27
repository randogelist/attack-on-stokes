import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c201 : genOK 201 = true := by decide +kernel
private theorem c202 : genOK 202 = true := by decide +kernel
private theorem c203 : genOK 203 = true := by decide +kernel
private theorem c204 : genOK 204 = true := by decide +kernel
private theorem c205 : genOK 205 = true := by decide +kernel
private theorem c206 : genOK 206 = true := by decide +kernel
private theorem c207 : genOK 207 = true := by decide +kernel
private theorem c208 : genOK 208 = true := by decide +kernel
private theorem c209 : genOK 209 = true := by decide +kernel
private theorem c210 : genOK 210 = true := by decide +kernel

theorem cols201 (j : ℕ) (hj : j < 10) : genOK (201+j) = true := by
  interval_cases j
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210

end LihWang.WX02.SmallReplay.Six
end
