import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c241 : genOK 241 = true := by decide +kernel
private theorem c242 : genOK 242 = true := by decide +kernel
private theorem c243 : genOK 243 = true := by decide +kernel
private theorem c244 : genOK 244 = true := by decide +kernel
private theorem c245 : genOK 245 = true := by decide +kernel
private theorem c246 : genOK 246 = true := by decide +kernel
private theorem c247 : genOK 247 = true := by decide +kernel
private theorem c248 : genOK 248 = true := by decide +kernel
private theorem c249 : genOK 249 = true := by decide +kernel
private theorem c250 : genOK 250 = true := by decide +kernel

theorem cols241 (j : ℕ) (hj : j < 10) : genOK (241+j) = true := by
  interval_cases j
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250

end LihWang.WX02.SmallReplay.Six
end
