import LihWang.WX02.Spine.SmallFourData

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private def batch (b : ℕ) : Bool :=
  (List.range 10).all fun k => decide (10*b+k ≥ 181) || book.nodeOK (10*b+k)

private theorem batch0 : batch 0 = true := by decide +kernel
private theorem batch1 : batch 1 = true := by decide +kernel
private theorem batch2 : batch 2 = true := by decide +kernel
private theorem batch3 : batch 3 = true := by decide +kernel
private theorem batch4 : batch 4 = true := by decide +kernel
private theorem batch5 : batch 5 = true := by decide +kernel
private theorem batch6 : batch 6 = true := by decide +kernel
private theorem batch7 : batch 7 = true := by decide +kernel
private theorem batch8 : batch 8 = true := by decide +kernel
private theorem batch9 : batch 9 = true := by decide +kernel
private theorem batch10 : batch 10 = true := by decide +kernel
private theorem batch11 : batch 11 = true := by decide +kernel
private theorem batch12 : batch 12 = true := by decide +kernel
private theorem batch13 : batch 13 = true := by decide +kernel
private theorem batch14 : batch 14 = true := by decide +kernel
private theorem batch15 : batch 15 = true := by decide +kernel
private theorem batch16 : batch 16 = true := by decide +kernel
private theorem batch17 : batch 17 = true := by decide +kernel
private theorem batch18 : batch 18 = true := by decide +kernel

private theorem allBatches (b : ℕ) (hb : b < 19) : batch b = true := by
  interval_cases b
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
  · exact batch13
  · exact batch14
  · exact batch15
  · exact batch16
  · exact batch17
  · exact batch18

theorem allNodes (k : ℕ) (hk : k < 181) : book.nodeOK k = true := by
  have ht := allBatches (k / 10) (by omega)
  unfold batch at ht
  have he := List.all_eq_true.mp ht (k % 10) (List.mem_range.mpr (by omega))
  change (decide (10*(k/10)+k%10 ≥ 181) || book.nodeOK (10*(k/10)+k%10)) = true at he
  rw [show 10 * (k / 10) + k % 10 = k by omega] at he
  simpa [show ¬ k ≥ 181 by omega] using he

def genOK (j : ℕ) : Bool := book.run 181 (generatorWords 4 j) (scaledEntry 4 j)

def controlOK (z : ℕ) : Bool := book.run 181 (controlWords z) (rhs z)

private theorem control0 : controlOK 0 = true := by decide +kernel
private theorem control1 : controlOK 1 = true := by decide +kernel
private theorem control2 : controlOK 2 = true := by decide +kernel

theorem allControls (z : ℕ) (hz : z < 3) : controlOK z = true := by
  interval_cases z
  · exact control0
  · exact control1
  · exact control2

end LihWang.WX02.SmallReplay.Four
end
