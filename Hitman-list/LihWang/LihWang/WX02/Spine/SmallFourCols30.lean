import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c30 : genOK 30 = true := by decide +kernel
private theorem c31 : genOK 31 = true := by decide +kernel
private theorem c32 : genOK 32 = true := by decide +kernel
private theorem c33 : genOK 33 = true := by decide +kernel
private theorem c34 : genOK 34 = true := by decide +kernel
private theorem c35 : genOK 35 = true := by decide +kernel
private theorem c36 : genOK 36 = true := by decide +kernel
private theorem c37 : genOK 37 = true := by decide +kernel
private theorem c38 : genOK 38 = true := by decide +kernel
private theorem c39 : genOK 39 = true := by decide +kernel

theorem cols30 (j : ℕ) (hj : j < 10) : genOK (30+j) = true := by
  interval_cases j
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39

end LihWang.WX02.SmallReplay.Four
end
