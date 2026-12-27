import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c361 : genOK 361 = true := by decide +kernel
private theorem c362 : genOK 362 = true := by decide +kernel
private theorem c363 : genOK 363 = true := by decide +kernel
private theorem c364 : genOK 364 = true := by decide +kernel
private theorem c365 : genOK 365 = true := by decide +kernel
private theorem c366 : genOK 366 = true := by decide +kernel
private theorem c367 : genOK 367 = true := by decide +kernel
private theorem c368 : genOK 368 = true := by decide +kernel
private theorem c369 : genOK 369 = true := by decide +kernel
private theorem c370 : genOK 370 = true := by decide +kernel

theorem cols361 (j : ℕ) (hj : j < 10) : genOK (361+j) = true := by
  interval_cases j
  · exact c361
  · exact c362
  · exact c363
  · exact c364
  · exact c365
  · exact c366
  · exact c367
  · exact c368
  · exact c369
  · exact c370

end LihWang.WX02.SmallReplay.Six
end
