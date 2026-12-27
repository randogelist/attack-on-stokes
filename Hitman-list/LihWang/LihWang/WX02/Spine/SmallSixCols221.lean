import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c221 : genOK 221 = true := by decide +kernel
private theorem c222 : genOK 222 = true := by decide +kernel
private theorem c223 : genOK 223 = true := by decide +kernel
private theorem c224 : genOK 224 = true := by decide +kernel
private theorem c225 : genOK 225 = true := by decide +kernel
private theorem c226 : genOK 226 = true := by decide +kernel
private theorem c227 : genOK 227 = true := by decide +kernel
private theorem c228 : genOK 228 = true := largest
private theorem c229 : genOK 229 = true := by decide +kernel
private theorem c230 : genOK 230 = true := by decide +kernel

theorem cols221 (j : ℕ) (hj : j < 10) : genOK (221+j) = true := by
  interval_cases j
  · exact c221
  · exact c222
  · exact c223
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230

end LihWang.WX02.SmallReplay.Six
end
