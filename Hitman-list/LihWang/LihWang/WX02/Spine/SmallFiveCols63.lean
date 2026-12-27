import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c63 : genOK 63 = true := by decide +kernel
private theorem c64 : genOK 64 = true := by decide +kernel
private theorem c65 : genOK 65 = true := by decide +kernel
private theorem c66 : genOK 66 = true := by decide +kernel
private theorem c67 : genOK 67 = true := by decide +kernel
private theorem c68 : genOK 68 = true := by decide +kernel
private theorem c69 : genOK 69 = true := by decide +kernel
private theorem c70 : genOK 70 = true := by decide +kernel
private theorem c71 : genOK 71 = true := by decide +kernel
private theorem c72 : genOK 72 = true := by decide +kernel

theorem cols63 (j : ℕ) (hj : j < 10) : genOK (63+j) = true := by
  interval_cases j
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72

end LihWang.WX02.SmallReplay.Five
end
