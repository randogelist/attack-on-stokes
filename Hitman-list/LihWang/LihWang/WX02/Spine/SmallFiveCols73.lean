import LihWang.WX02.Spine.SmallFiveNodes

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c73 : genOK 73 = true := by decide +kernel
private theorem c74 : genOK 74 = true := by decide +kernel
private theorem c75 : genOK 75 = true := by decide +kernel
private theorem c76 : genOK 76 = true := by decide +kernel
private theorem c77 : genOK 77 = true := by decide +kernel
private theorem c78 : genOK 78 = true := by decide +kernel
private theorem c79 : genOK 79 = true := by decide +kernel
private theorem c80 : genOK 80 = true := by decide +kernel
private theorem c81 : genOK 81 = true := by decide +kernel
private theorem c82 : genOK 82 = true := by decide +kernel

theorem cols73 (j : ℕ) (hj : j < 10) : genOK (73+j) = true := by
  interval_cases j
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82

end LihWang.WX02.SmallReplay.Five
end
