import LihWang.WX02.Spine.SmallSixNodes

/-! Column 228 attains the largest expansion size. Every order-six
column batch uses this same check before starting its own calculations. -/
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 131072 in
theorem largest : genOK 228 = true := by decide +kernel

end LihWang.WX02.SmallReplay.Six
