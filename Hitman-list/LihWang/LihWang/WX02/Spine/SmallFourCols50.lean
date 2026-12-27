import LihWang.WX02.Spine.SmallFourNodes

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem c50 : genOK 50 = true := by decide +kernel
private theorem c51 : genOK 51 = true := by decide +kernel
private theorem c52 : genOK 52 = true := by decide +kernel

theorem cols50 (j : ℕ) (hj : j < 3) : genOK (50+j) = true := by
  interval_cases j
  · exact c50
  · exact c51
  · exact c52

end LihWang.WX02.SmallReplay.Four
end
