import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c53 : genOK 53 = true := by decide +kernel
private theorem c54 : genOK 54 = true := by decide +kernel
private theorem c55 : genOK 55 = true := by decide +kernel
private theorem c56 : genOK 56 = true := by decide +kernel
private theorem c57 : genOK 57 = true := by decide +kernel
private theorem c58 : genOK 58 = true := by decide +kernel
private theorem c59 : genOK 59 = true := by decide +kernel
private theorem c60 : genOK 60 = true := by decide +kernel
private theorem c61 : genOK 61 = true := by decide +kernel
private theorem c62 : genOK 62 = true := by decide +kernel

theorem cols53 (j : ℕ) (hj : j < 10) : genOK (53+j) = true := by
  interval_cases j
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62

end LihWang.WX02.SmallReplay.Five
end
