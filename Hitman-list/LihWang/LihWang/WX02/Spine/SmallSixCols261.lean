import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c261 : genOK 261 = true := by decide +kernel
private theorem c262 : genOK 262 = true := by decide +kernel
private theorem c263 : genOK 263 = true := by decide +kernel
private theorem c264 : genOK 264 = true := by decide +kernel
private theorem c265 : genOK 265 = true := by decide +kernel
private theorem c266 : genOK 266 = true := by decide +kernel
private theorem c267 : genOK 267 = true := by decide +kernel
private theorem c268 : genOK 268 = true := by decide +kernel
private theorem c269 : genOK 269 = true := by decide +kernel
private theorem c270 : genOK 270 = true := by decide +kernel

theorem cols261 (j : ℕ) (hj : j < 10) : genOK (261+j) = true := by
  interval_cases j
  · exact c261
  · exact c262
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
  · exact c270

end LihWang.WX02.SmallReplay.Six
end
