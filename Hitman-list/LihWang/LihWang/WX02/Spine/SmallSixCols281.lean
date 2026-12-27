import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c281 : genOK 281 = true := by decide +kernel
private theorem c282 : genOK 282 = true := by decide +kernel
private theorem c283 : genOK 283 = true := by decide +kernel
private theorem c284 : genOK 284 = true := by decide +kernel
private theorem c285 : genOK 285 = true := by decide +kernel
private theorem c286 : genOK 286 = true := by decide +kernel
private theorem c287 : genOK 287 = true := by decide +kernel
private theorem c288 : genOK 288 = true := by decide +kernel
private theorem c289 : genOK 289 = true := by decide +kernel
private theorem c290 : genOK 290 = true := by decide +kernel

theorem cols281 (j : ℕ) (hj : j < 10) : genOK (281+j) = true := by
  interval_cases j
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287
  · exact c288
  · exact c289
  · exact c290

end LihWang.WX02.SmallReplay.Six
end
