import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c0 : genOK 0 = true := by decide +kernel
private theorem c1 : genOK 1 = true := by decide +kernel
private theorem c2 : genOK 2 = true := by decide +kernel
private theorem c3 : genOK 3 = true := by decide +kernel
private theorem c4 : genOK 4 = true := by decide +kernel
private theorem c5 : genOK 5 = true := by decide +kernel
private theorem c6 : genOK 6 = true := by decide +kernel
private theorem c7 : genOK 7 = true := by decide +kernel
private theorem c8 : genOK 8 = true := by decide +kernel
private theorem c9 : genOK 9 = true := by decide +kernel

theorem cols0 (j : ℕ) (hj : j < 10) : genOK (0+j) = true := by
  interval_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9

end LihWang.WX02.SmallReplay.Four
end
