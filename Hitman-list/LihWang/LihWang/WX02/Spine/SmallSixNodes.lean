import LihWang.WX02.Spine.SmallSixData

/-! Order six. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Six

set_option maxHeartbeats 60000000
set_option maxRecDepth 131072

private def batch (b : ℕ) : Bool :=
  (List.range 10).all fun k => decide (10*b+k ≥ 645) || book.nodeOK (10*b+k)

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
private theorem batch19 : batch 19 = true := by decide +kernel
private theorem batch20 : batch 20 = true := by decide +kernel
private theorem batch21 : batch 21 = true := by decide +kernel
private theorem batch22 : batch 22 = true := by decide +kernel
private theorem batch23 : batch 23 = true := by decide +kernel
private theorem batch24 : batch 24 = true := by decide +kernel
private theorem batch25 : batch 25 = true := by decide +kernel
private theorem batch26 : batch 26 = true := by decide +kernel
private theorem batch27 : batch 27 = true := by decide +kernel
private theorem batch28 : batch 28 = true := by decide +kernel
private theorem batch29 : batch 29 = true := by decide +kernel
private theorem batch30 : batch 30 = true := by decide +kernel
private theorem batch31 : batch 31 = true := by decide +kernel
private theorem batch32 : batch 32 = true := by decide +kernel
private theorem batch33 : batch 33 = true := by decide +kernel
private theorem batch34 : batch 34 = true := by decide +kernel
private theorem batch35 : batch 35 = true := by decide +kernel
private theorem batch36 : batch 36 = true := by decide +kernel
private theorem batch37 : batch 37 = true := by decide +kernel
private theorem batch38 : batch 38 = true := by decide +kernel
private theorem batch39 : batch 39 = true := by decide +kernel
private theorem batch40 : batch 40 = true := by decide +kernel
private theorem batch41 : batch 41 = true := by decide +kernel
private theorem batch42 : batch 42 = true := by decide +kernel
private theorem batch43 : batch 43 = true := by decide +kernel
private theorem batch44 : batch 44 = true := by decide +kernel
private theorem batch45 : batch 45 = true := by decide +kernel
private theorem batch46 : batch 46 = true := by decide +kernel
private theorem batch47 : batch 47 = true := by decide +kernel
private theorem batch48 : batch 48 = true := by decide +kernel
private theorem batch49 : batch 49 = true := by decide +kernel
private theorem batch50 : batch 50 = true := by decide +kernel
private theorem batch51 : batch 51 = true := by decide +kernel
private theorem batch52 : batch 52 = true := by decide +kernel
private theorem batch53 : batch 53 = true := by decide +kernel
private theorem batch54 : batch 54 = true := by decide +kernel
private theorem batch55 : batch 55 = true := by decide +kernel
private theorem batch56 : batch 56 = true := by decide +kernel
private theorem batch57 : batch 57 = true := by decide +kernel
private theorem batch58 : batch 58 = true := by decide +kernel
private theorem batch59 : batch 59 = true := by decide +kernel
private theorem batch60 : batch 60 = true := by decide +kernel
private theorem batch61 : batch 61 = true := by decide +kernel
private theorem batch62 : batch 62 = true := by decide +kernel
private theorem batch63 : batch 63 = true := by decide +kernel
private theorem batch64 : batch 64 = true := by decide +kernel

private theorem allBatches (b : ℕ) (hb : b < 65) : batch b = true := by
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
  · exact batch19
  · exact batch20
  · exact batch21
  · exact batch22
  · exact batch23
  · exact batch24
  · exact batch25
  · exact batch26
  · exact batch27
  · exact batch28
  · exact batch29
  · exact batch30
  · exact batch31
  · exact batch32
  · exact batch33
  · exact batch34
  · exact batch35
  · exact batch36
  · exact batch37
  · exact batch38
  · exact batch39
  · exact batch40
  · exact batch41
  · exact batch42
  · exact batch43
  · exact batch44
  · exact batch45
  · exact batch46
  · exact batch47
  · exact batch48
  · exact batch49
  · exact batch50
  · exact batch51
  · exact batch52
  · exact batch53
  · exact batch54
  · exact batch55
  · exact batch56
  · exact batch57
  · exact batch58
  · exact batch59
  · exact batch60
  · exact batch61
  · exact batch62
  · exact batch63
  · exact batch64

theorem allNodes (k : ℕ) (hk : k < 645) : book.nodeOK k = true := by
  have ht := allBatches (k / 10) (by omega)
  unfold batch at ht
  have he := List.all_eq_true.mp ht (k % 10) (List.mem_range.mpr (by omega))
  change (decide (10*(k/10)+k%10 ≥ 645) || book.nodeOK (10*(k/10)+k%10)) = true at he
  rw [show 10 * (k / 10) + k % 10 = k by omega] at he
  simpa [show ¬ k ≥ 645 by omega] using he

def genOK (j : ℕ) : Bool := book.run 645 (generatorWords 6 j) (scaledEntry 6 j)

def controlOK (z : ℕ) : Bool := book.run 645 (controlWords (7+z)) (rhs (7+z))

private theorem control0 : controlOK 0 = true := by decide +kernel
private theorem control1 : controlOK 1 = true := by decide +kernel
private theorem control2 : controlOK 2 = true := by decide +kernel
private theorem control3 : controlOK 3 = true := by decide +kernel
private theorem control4 : controlOK 4 = true := by decide +kernel

theorem allControls (z : ℕ) (hz : z < 5) : controlOK z = true := by
  interval_cases z
  · exact control0
  · exact control1
  · exact control2
  · exact control3
  · exact control4

end LihWang.WX02.SmallReplay.Six
end
