import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c231 : genOK 231 = true := by decide +kernel
private theorem c232 : genOK 232 = true := by decide +kernel
private theorem c233 : genOK 233 = true := by decide +kernel
private theorem c234 : genOK 234 = true := by decide +kernel
private theorem c235 : genOK 235 = true := by decide +kernel
private theorem c236 : genOK 236 = true := by decide +kernel
private theorem c237 : genOK 237 = true := by decide +kernel
private theorem c238 : genOK 238 = true := by decide +kernel
private theorem c239 : genOK 239 = true := by decide +kernel
private theorem c240 : genOK 240 = true := by decide +kernel

theorem cols231 (j : ℕ) (hj : j < 10) : genOK (231+j) = true := by
  interval_cases j
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240

end LihWang.WX02.SmallReplay.Six
end
