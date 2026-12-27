import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c83 : genOK 83 = true := by decide +kernel
private theorem c84 : genOK 84 = true := by decide +kernel
private theorem c85 : genOK 85 = true := by decide +kernel
private theorem c86 : genOK 86 = true := by decide +kernel
private theorem c87 : genOK 87 = true := by decide +kernel
private theorem c88 : genOK 88 = true := by decide +kernel
private theorem c89 : genOK 89 = true := by decide +kernel
private theorem c90 : genOK 90 = true := by decide +kernel
private theorem c91 : genOK 91 = true := by decide +kernel
private theorem c92 : genOK 92 = true := by decide +kernel

theorem cols83 (j : ℕ) (hj : j < 10) : genOK (83+j) = true := by
  interval_cases j
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92

end LihWang.WX02.SmallReplay.Five
end
