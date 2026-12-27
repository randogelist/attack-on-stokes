import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c211 : genOK 211 = true := by decide +kernel
private theorem c212 : genOK 212 = true := by decide +kernel
private theorem c213 : genOK 213 = true := by decide +kernel
private theorem c214 : genOK 214 = true := by decide +kernel
private theorem c215 : genOK 215 = true := by decide +kernel
private theorem c216 : genOK 216 = true := by decide +kernel
private theorem c217 : genOK 217 = true := by decide +kernel
private theorem c218 : genOK 218 = true := by decide +kernel
private theorem c219 : genOK 219 = true := by decide +kernel
private theorem c220 : genOK 220 = true := by decide +kernel

theorem cols211 (j : ℕ) (hj : j < 10) : genOK (211+j) = true := by
  interval_cases j
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220

end LihWang.WX02.SmallReplay.Six
end
