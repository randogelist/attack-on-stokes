import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c371 : genOK 371 = true := by decide +kernel
private theorem c372 : genOK 372 = true := by decide +kernel
private theorem c373 : genOK 373 = true := by decide +kernel
private theorem c374 : genOK 374 = true := by decide +kernel
private theorem c375 : genOK 375 = true := by decide +kernel
private theorem c376 : genOK 376 = true := by decide +kernel
private theorem c377 : genOK 377 = true := by decide +kernel
private theorem c378 : genOK 378 = true := by decide +kernel

theorem cols371 (j : ℕ) (hj : j < 8) : genOK (371+j) = true := by
  interval_cases j
  · exact c371
  · exact c372
  · exact c373
  · exact c374
  · exact c375
  · exact c376
  · exact c377
  · exact c378

end LihWang.WX02.SmallReplay.Six
end
