import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c10 : genOK 10 = true := by decide +kernel
private theorem c11 : genOK 11 = true := by decide +kernel
private theorem c12 : genOK 12 = true := by decide +kernel
private theorem c13 : genOK 13 = true := by decide +kernel
private theorem c14 : genOK 14 = true := by decide +kernel
private theorem c15 : genOK 15 = true := by decide +kernel
private theorem c16 : genOK 16 = true := by decide +kernel
private theorem c17 : genOK 17 = true := by decide +kernel
private theorem c18 : genOK 18 = true := by decide +kernel
private theorem c19 : genOK 19 = true := by decide +kernel

theorem cols10 (j : ℕ) (hj : j < 10) : genOK (10+j) = true := by
  interval_cases j
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19

end LihWang.WX02.SmallReplay.Four
end
