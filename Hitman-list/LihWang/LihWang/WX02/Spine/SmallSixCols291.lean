import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c291 : genOK 291 = true := by decide +kernel
private theorem c292 : genOK 292 = true := by decide +kernel
private theorem c293 : genOK 293 = true := by decide +kernel
private theorem c294 : genOK 294 = true := by decide +kernel
private theorem c295 : genOK 295 = true := by decide +kernel
private theorem c296 : genOK 296 = true := by decide +kernel
private theorem c297 : genOK 297 = true := by decide +kernel
private theorem c298 : genOK 298 = true := by decide +kernel
private theorem c299 : genOK 299 = true := by decide +kernel
private theorem c300 : genOK 300 = true := by decide +kernel

theorem cols291 (j : ℕ) (hj : j < 10) : genOK (291+j) = true := by
  interval_cases j
  · exact c291
  · exact c292
  · exact c293
  · exact c294
  · exact c295
  · exact c296
  · exact c297
  · exact c298
  · exact c299
  · exact c300

end LihWang.WX02.SmallReplay.Six
end
