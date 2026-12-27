import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c40 : genOK 40 = true := by decide +kernel
private theorem c41 : genOK 41 = true := by decide +kernel
private theorem c42 : genOK 42 = true := by decide +kernel
private theorem c43 : genOK 43 = true := by decide +kernel
private theorem c44 : genOK 44 = true := by decide +kernel
private theorem c45 : genOK 45 = true := by decide +kernel
private theorem c46 : genOK 46 = true := by decide +kernel
private theorem c47 : genOK 47 = true := by decide +kernel
private theorem c48 : genOK 48 = true := by decide +kernel
private theorem c49 : genOK 49 = true := by decide +kernel

theorem cols40 (j : ℕ) (hj : j < 10) : genOK (40+j) = true := by
  interval_cases j
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49

end LihWang.WX02.SmallReplay.Four
end
