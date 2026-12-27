import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c251 : genOK 251 = true := by decide +kernel
private theorem c252 : genOK 252 = true := by decide +kernel
private theorem c253 : genOK 253 = true := by decide +kernel
private theorem c254 : genOK 254 = true := by decide +kernel
private theorem c255 : genOK 255 = true := by decide +kernel
private theorem c256 : genOK 256 = true := by decide +kernel
private theorem c257 : genOK 257 = true := by decide +kernel
private theorem c258 : genOK 258 = true := by decide +kernel
private theorem c259 : genOK 259 = true := by decide +kernel
private theorem c260 : genOK 260 = true := by decide +kernel

theorem cols251 (j : ℕ) (hj : j < 10) : genOK (251+j) = true := by
  interval_cases j
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260

end LihWang.WX02.SmallReplay.Six
end
