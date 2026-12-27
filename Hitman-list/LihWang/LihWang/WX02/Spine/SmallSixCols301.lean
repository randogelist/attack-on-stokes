import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c301 : genOK 301 = true := by decide +kernel
private theorem c302 : genOK 302 = true := by decide +kernel
private theorem c303 : genOK 303 = true := by decide +kernel
private theorem c304 : genOK 304 = true := by decide +kernel
private theorem c305 : genOK 305 = true := by decide +kernel
private theorem c306 : genOK 306 = true := by decide +kernel
private theorem c307 : genOK 307 = true := by decide +kernel
private theorem c308 : genOK 308 = true := by decide +kernel
private theorem c309 : genOK 309 = true := by decide +kernel
private theorem c310 : genOK 310 = true := by decide +kernel

theorem cols301 (j : ℕ) (hj : j < 10) : genOK (301+j) = true := by
  interval_cases j
  · exact c301
  · exact c302
  · exact c303
  · exact c304
  · exact c305
  · exact c306
  · exact c307
  · exact c308
  · exact c309
  · exact c310

end LihWang.WX02.SmallReplay.Six
end
