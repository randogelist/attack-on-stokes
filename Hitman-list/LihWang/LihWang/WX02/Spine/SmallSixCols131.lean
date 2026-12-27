import LihWang.WX02.Spine.SmallSixLargest

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private theorem c131 : genOK 131 = true := by decide +kernel
private theorem c132 : genOK 132 = true := by decide +kernel
private theorem c133 : genOK 133 = true := by decide +kernel
private theorem c134 : genOK 134 = true := by decide +kernel
private theorem c135 : genOK 135 = true := by decide +kernel
private theorem c136 : genOK 136 = true := by decide +kernel
private theorem c137 : genOK 137 = true := by decide +kernel
private theorem c138 : genOK 138 = true := by decide +kernel
private theorem c139 : genOK 139 = true := by decide +kernel
private theorem c140 : genOK 140 = true := by decide +kernel

theorem cols131 (j : ℕ) (hj : j < 10) : genOK (131+j) = true := by
  interval_cases j
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140

end LihWang.WX02.SmallReplay.Six
end
