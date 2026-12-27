import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c103 : genOK 103 = true := by decide +kernel
private theorem c104 : genOK 104 = true := by decide +kernel
private theorem c105 : genOK 105 = true := by decide +kernel
private theorem c106 : genOK 106 = true := by decide +kernel
private theorem c107 : genOK 107 = true := by decide +kernel
private theorem c108 : genOK 108 = true := by decide +kernel
private theorem c109 : genOK 109 = true := by decide +kernel
private theorem c110 : genOK 110 = true := by decide +kernel
private theorem c111 : genOK 111 = true := by decide +kernel
private theorem c112 : genOK 112 = true := by decide +kernel

theorem cols103 (j : ℕ) (hj : j < 10) : genOK (103+j) = true := by
  interval_cases j
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112

end LihWang.WX02.SmallReplay.Five
end
