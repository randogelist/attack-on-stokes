import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c151 : genOK 151 = true := by decide +kernel
private theorem c152 : genOK 152 = true := by decide +kernel
private theorem c153 : genOK 153 = true := by decide +kernel
private theorem c154 : genOK 154 = true := by decide +kernel
private theorem c155 : genOK 155 = true := by decide +kernel
private theorem c156 : genOK 156 = true := by decide +kernel
private theorem c157 : genOK 157 = true := by decide +kernel
private theorem c158 : genOK 158 = true := by decide +kernel
private theorem c159 : genOK 159 = true := by decide +kernel
private theorem c160 : genOK 160 = true := by decide +kernel

theorem cols151 (j : ℕ) (hj : j < 10) : genOK (151+j) = true := by
  interval_cases j
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159
  · exact c160

end LihWang.WX02.SmallReplay.Six
end
