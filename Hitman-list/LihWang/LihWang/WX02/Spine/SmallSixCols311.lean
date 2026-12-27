import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c311 : genOK 311 = true := by decide +kernel
private theorem c312 : genOK 312 = true := by decide +kernel
private theorem c313 : genOK 313 = true := by decide +kernel
private theorem c314 : genOK 314 = true := by decide +kernel
private theorem c315 : genOK 315 = true := by decide +kernel
private theorem c316 : genOK 316 = true := by decide +kernel
private theorem c317 : genOK 317 = true := by decide +kernel
private theorem c318 : genOK 318 = true := by decide +kernel
private theorem c319 : genOK 319 = true := by decide +kernel
private theorem c320 : genOK 320 = true := by decide +kernel

theorem cols311 (j : ℕ) (hj : j < 10) : genOK (311+j) = true := by
  interval_cases j
  · exact c311
  · exact c312
  · exact c313
  · exact c314
  · exact c315
  · exact c316
  · exact c317
  · exact c318
  · exact c319
  · exact c320

end LihWang.WX02.SmallReplay.Six
end
