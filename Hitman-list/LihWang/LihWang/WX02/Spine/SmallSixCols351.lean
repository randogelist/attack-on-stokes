import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c351 : genOK 351 = true := by decide +kernel
private theorem c352 : genOK 352 = true := by decide +kernel
private theorem c353 : genOK 353 = true := by decide +kernel
private theorem c354 : genOK 354 = true := by decide +kernel
private theorem c355 : genOK 355 = true := by decide +kernel
private theorem c356 : genOK 356 = true := by decide +kernel
private theorem c357 : genOK 357 = true := by decide +kernel
private theorem c358 : genOK 358 = true := by decide +kernel
private theorem c359 : genOK 359 = true := by decide +kernel
private theorem c360 : genOK 360 = true := by decide +kernel

theorem cols351 (j : ℕ) (hj : j < 10) : genOK (351+j) = true := by
  interval_cases j
  · exact c351
  · exact c352
  · exact c353
  · exact c354
  · exact c355
  · exact c356
  · exact c357
  · exact c358
  · exact c359
  · exact c360

end LihWang.WX02.SmallReplay.Six
end
