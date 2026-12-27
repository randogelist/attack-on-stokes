import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c331 : genOK 331 = true := by decide +kernel
private theorem c332 : genOK 332 = true := by decide +kernel
private theorem c333 : genOK 333 = true := by decide +kernel
private theorem c334 : genOK 334 = true := by decide +kernel
private theorem c335 : genOK 335 = true := by decide +kernel
private theorem c336 : genOK 336 = true := by decide +kernel
private theorem c337 : genOK 337 = true := by decide +kernel
private theorem c338 : genOK 338 = true := by decide +kernel
private theorem c339 : genOK 339 = true := by decide +kernel
private theorem c340 : genOK 340 = true := by decide +kernel

theorem cols331 (j : ℕ) (hj : j < 10) : genOK (331+j) = true := by
  interval_cases j
  · exact c331
  · exact c332
  · exact c333
  · exact c334
  · exact c335
  · exact c336
  · exact c337
  · exact c338
  · exact c339
  · exact c340

end LihWang.WX02.SmallReplay.Six
end
