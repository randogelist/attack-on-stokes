import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c181 : genOK 181 = true := by decide +kernel
private theorem c182 : genOK 182 = true := by decide +kernel
private theorem c183 : genOK 183 = true := by decide +kernel
private theorem c184 : genOK 184 = true := by decide +kernel
private theorem c185 : genOK 185 = true := by decide +kernel
private theorem c186 : genOK 186 = true := by decide +kernel
private theorem c187 : genOK 187 = true := by decide +kernel
private theorem c188 : genOK 188 = true := by decide +kernel
private theorem c189 : genOK 189 = true := by decide +kernel
private theorem c190 : genOK 190 = true := by decide +kernel

theorem cols181 (j : ℕ) (hj : j < 10) : genOK (181+j) = true := by
  interval_cases j
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190

end LihWang.WX02.SmallReplay.Six
end
