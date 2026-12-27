import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c171 : genOK 171 = true := by decide +kernel
private theorem c172 : genOK 172 = true := by decide +kernel
private theorem c173 : genOK 173 = true := by decide +kernel
private theorem c174 : genOK 174 = true := by decide +kernel
private theorem c175 : genOK 175 = true := by decide +kernel
private theorem c176 : genOK 176 = true := by decide +kernel
private theorem c177 : genOK 177 = true := by decide +kernel
private theorem c178 : genOK 178 = true := by decide +kernel
private theorem c179 : genOK 179 = true := by decide +kernel
private theorem c180 : genOK 180 = true := by decide +kernel

theorem cols171 (j : ℕ) (hj : j < 10) : genOK (171+j) = true := by
  interval_cases j
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180

end LihWang.WX02.SmallReplay.Six
end
