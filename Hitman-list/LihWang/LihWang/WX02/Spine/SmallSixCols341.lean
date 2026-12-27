import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c341 : genOK 341 = true := by decide +kernel
private theorem c342 : genOK 342 = true := by decide +kernel
private theorem c343 : genOK 343 = true := by decide +kernel
private theorem c344 : genOK 344 = true := by decide +kernel
private theorem c345 : genOK 345 = true := by decide +kernel
private theorem c346 : genOK 346 = true := by decide +kernel
private theorem c347 : genOK 347 = true := by decide +kernel
private theorem c348 : genOK 348 = true := by decide +kernel
private theorem c349 : genOK 349 = true := by decide +kernel
private theorem c350 : genOK 350 = true := by decide +kernel

theorem cols341 (j : ℕ) (hj : j < 10) : genOK (341+j) = true := by
  interval_cases j
  · exact c341
  · exact c342
  · exact c343
  · exact c344
  · exact c345
  · exact c346
  · exact c347
  · exact c348
  · exact c349
  · exact c350

end LihWang.WX02.SmallReplay.Six
end
