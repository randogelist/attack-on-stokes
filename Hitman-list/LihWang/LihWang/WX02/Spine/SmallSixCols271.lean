import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c271 : genOK 271 = true := by decide +kernel
private theorem c272 : genOK 272 = true := by decide +kernel
private theorem c273 : genOK 273 = true := by decide +kernel
private theorem c274 : genOK 274 = true := by decide +kernel
private theorem c275 : genOK 275 = true := by decide +kernel
private theorem c276 : genOK 276 = true := by decide +kernel
private theorem c277 : genOK 277 = true := by decide +kernel
private theorem c278 : genOK 278 = true := by decide +kernel
private theorem c279 : genOK 279 = true := by decide +kernel
private theorem c280 : genOK 280 = true := by decide +kernel

theorem cols271 (j : ℕ) (hj : j < 10) : genOK (271+j) = true := by
  interval_cases j
  · exact c271
  · exact c272
  · exact c273
  · exact c274
  · exact c275
  · exact c276
  · exact c277
  · exact c278
  · exact c279
  · exact c280

end LihWang.WX02.SmallReplay.Six
end
