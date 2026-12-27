import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c321 : genOK 321 = true := by decide +kernel
private theorem c322 : genOK 322 = true := by decide +kernel
private theorem c323 : genOK 323 = true := by decide +kernel
private theorem c324 : genOK 324 = true := by decide +kernel
private theorem c325 : genOK 325 = true := by decide +kernel
private theorem c326 : genOK 326 = true := by decide +kernel
private theorem c327 : genOK 327 = true := by decide +kernel
private theorem c328 : genOK 328 = true := by decide +kernel
private theorem c329 : genOK 329 = true := by decide +kernel
private theorem c330 : genOK 330 = true := by decide +kernel

theorem cols321 (j : ℕ) (hj : j < 10) : genOK (321+j) = true := by
  interval_cases j
  · exact c321
  · exact c322
  · exact c323
  · exact c324
  · exact c325
  · exact c326
  · exact c327
  · exact c328
  · exact c329
  · exact c330

end LihWang.WX02.SmallReplay.Six
end
