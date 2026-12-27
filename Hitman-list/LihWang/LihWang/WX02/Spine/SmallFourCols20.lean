import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c20 : genOK 20 = true := by decide +kernel
private theorem c21 : genOK 21 = true := by decide +kernel
private theorem c22 : genOK 22 = true := by decide +kernel
private theorem c23 : genOK 23 = true := by decide +kernel
private theorem c24 : genOK 24 = true := by decide +kernel
private theorem c25 : genOK 25 = true := by decide +kernel
private theorem c26 : genOK 26 = true := by decide +kernel
private theorem c27 : genOK 27 = true := by decide +kernel
private theorem c28 : genOK 28 = true := by decide +kernel
private theorem c29 : genOK 29 = true := by decide +kernel

theorem cols20 (j : ℕ) (hj : j < 10) : genOK (20+j) = true := by
  interval_cases j
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29

end LihWang.WX02.SmallReplay.Four
end
