import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c93 : genOK 93 = true := by decide +kernel
private theorem c94 : genOK 94 = true := by decide +kernel
private theorem c95 : genOK 95 = true := by decide +kernel
private theorem c96 : genOK 96 = true := by decide +kernel
private theorem c97 : genOK 97 = true := by decide +kernel
private theorem c98 : genOK 98 = true := by decide +kernel
private theorem c99 : genOK 99 = true := by decide +kernel
private theorem c100 : genOK 100 = true := by decide +kernel
private theorem c101 : genOK 101 = true := by decide +kernel
private theorem c102 : genOK 102 = true := by decide +kernel

theorem cols93 (j : ℕ) (hj : j < 10) : genOK (93+j) = true := by
  interval_cases j
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102

end LihWang.WX02.SmallReplay.Five
end
