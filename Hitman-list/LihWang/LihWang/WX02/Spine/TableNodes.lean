import LihWang.WX02.Spine.TableCells

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private def batch (q b : ℕ) : Bool :=
  (List.range 10).all fun k => book.nodeOK q (10*b+k)

private theorem check0_0 : batch 0 0 = true := by decide +kernel
private theorem check0_1 : batch 0 1 = true := by decide +kernel
private theorem check0_2 : batch 0 2 = true := by decide +kernel
private theorem check0_3 : batch 0 3 = true := by decide +kernel
private theorem check0_4 : batch 0 4 = true := by decide +kernel
private theorem check0_5 : batch 0 5 = true := by decide +kernel
private theorem check0_6 : batch 0 6 = true := by decide +kernel
private theorem check0_7 : batch 0 7 = true := by decide +kernel
private theorem check0_8 : batch 0 8 = true := by decide +kernel
private theorem check0_9 : batch 0 9 = true := by decide +kernel
private theorem check0_10 : batch 0 10 = true := by decide +kernel
private theorem check0_11 : batch 0 11 = true := by decide +kernel
private theorem check0_12 : batch 0 12 = true := by decide +kernel
private theorem check0_13 : batch 0 13 = true := by decide +kernel
private theorem check0_14 : batch 0 14 = true := by decide +kernel
private theorem check0_15 : batch 0 15 = true := by decide +kernel
private theorem check0_16 : batch 0 16 = true := by decide +kernel
private theorem check0_17 : batch 0 17 = true := by decide +kernel
private theorem check0_18 : batch 0 18 = true := by decide +kernel
private theorem check0_19 : batch 0 19 = true := by decide +kernel
private theorem check0_20 : batch 0 20 = true := by decide +kernel
private theorem check0_21 : batch 0 21 = true := by decide +kernel
private theorem check0_22 : batch 0 22 = true := by decide +kernel
private theorem check0_23 : batch 0 23 = true := by decide +kernel
private theorem check0_24 : batch 0 24 = true := by decide +kernel
private theorem check0_25 : batch 0 25 = true := by decide +kernel
private theorem check0_26 : batch 0 26 = true := by decide +kernel
private theorem check0_27 : batch 0 27 = true := by decide +kernel
private theorem check0_28 : batch 0 28 = true := by decide +kernel
private theorem check0_29 : batch 0 29 = true := by decide +kernel
private theorem check0_30 : batch 0 30 = true := by decide +kernel
private theorem check0_31 : batch 0 31 = true := by decide +kernel
private theorem check0_32 : batch 0 32 = true := by decide +kernel
private theorem check0_33 : batch 0 33 = true := by decide +kernel
private theorem check0_34 : batch 0 34 = true := by decide +kernel

private theorem block0 (b : ℕ) (hb : b < 35) : batch 0 b = true := by
  interval_cases b
  · exact check0_0
  · exact check0_1
  · exact check0_2
  · exact check0_3
  · exact check0_4
  · exact check0_5
  · exact check0_6
  · exact check0_7
  · exact check0_8
  · exact check0_9
  · exact check0_10
  · exact check0_11
  · exact check0_12
  · exact check0_13
  · exact check0_14
  · exact check0_15
  · exact check0_16
  · exact check0_17
  · exact check0_18
  · exact check0_19
  · exact check0_20
  · exact check0_21
  · exact check0_22
  · exact check0_23
  · exact check0_24
  · exact check0_25
  · exact check0_26
  · exact check0_27
  · exact check0_28
  · exact check0_29
  · exact check0_30
  · exact check0_31
  · exact check0_32
  · exact check0_33
  · exact check0_34

private theorem check1_0 : batch 1 0 = true := by decide +kernel
private theorem check1_1 : batch 1 1 = true := by decide +kernel
private theorem check1_2 : batch 1 2 = true := by decide +kernel
private theorem check1_3 : batch 1 3 = true := by decide +kernel
private theorem check1_4 : batch 1 4 = true := by decide +kernel
private theorem check1_5 : batch 1 5 = true := by decide +kernel
private theorem check1_6 : batch 1 6 = true := by decide +kernel
private theorem check1_7 : batch 1 7 = true := by decide +kernel
private theorem check1_8 : batch 1 8 = true := by decide +kernel
private theorem check1_9 : batch 1 9 = true := by decide +kernel
private theorem check1_10 : batch 1 10 = true := by decide +kernel
private theorem check1_11 : batch 1 11 = true := by decide +kernel
private theorem check1_12 : batch 1 12 = true := by decide +kernel
private theorem check1_13 : batch 1 13 = true := by decide +kernel
private theorem check1_14 : batch 1 14 = true := by decide +kernel
private theorem check1_15 : batch 1 15 = true := by decide +kernel
private theorem check1_16 : batch 1 16 = true := by decide +kernel
private theorem check1_17 : batch 1 17 = true := by decide +kernel
private theorem check1_18 : batch 1 18 = true := by decide +kernel
private theorem check1_19 : batch 1 19 = true := by decide +kernel
private theorem check1_20 : batch 1 20 = true := by decide +kernel
private theorem check1_21 : batch 1 21 = true := by decide +kernel
private theorem check1_22 : batch 1 22 = true := by decide +kernel
private theorem check1_23 : batch 1 23 = true := by decide +kernel
private theorem check1_24 : batch 1 24 = true := by decide +kernel
private theorem check1_25 : batch 1 25 = true := by decide +kernel
private theorem check1_26 : batch 1 26 = true := by decide +kernel
private theorem check1_27 : batch 1 27 = true := by decide +kernel
private theorem check1_28 : batch 1 28 = true := by decide +kernel
private theorem check1_29 : batch 1 29 = true := by decide +kernel
private theorem check1_30 : batch 1 30 = true := by decide +kernel
private theorem check1_31 : batch 1 31 = true := by decide +kernel
private theorem check1_32 : batch 1 32 = true := by decide +kernel
private theorem check1_33 : batch 1 33 = true := by decide +kernel
private theorem check1_34 : batch 1 34 = true := by decide +kernel

private theorem block1 (b : ℕ) (hb : b < 35) : batch 1 b = true := by
  interval_cases b
  · exact check1_0
  · exact check1_1
  · exact check1_2
  · exact check1_3
  · exact check1_4
  · exact check1_5
  · exact check1_6
  · exact check1_7
  · exact check1_8
  · exact check1_9
  · exact check1_10
  · exact check1_11
  · exact check1_12
  · exact check1_13
  · exact check1_14
  · exact check1_15
  · exact check1_16
  · exact check1_17
  · exact check1_18
  · exact check1_19
  · exact check1_20
  · exact check1_21
  · exact check1_22
  · exact check1_23
  · exact check1_24
  · exact check1_25
  · exact check1_26
  · exact check1_27
  · exact check1_28
  · exact check1_29
  · exact check1_30
  · exact check1_31
  · exact check1_32
  · exact check1_33
  · exact check1_34

private theorem check2_0 : batch 2 0 = true := by decide +kernel
private theorem check2_1 : batch 2 1 = true := by decide +kernel
private theorem check2_2 : batch 2 2 = true := by decide +kernel
private theorem check2_3 : batch 2 3 = true := by decide +kernel
private theorem check2_4 : batch 2 4 = true := by decide +kernel
private theorem check2_5 : batch 2 5 = true := by decide +kernel
private theorem check2_6 : batch 2 6 = true := by decide +kernel
private theorem check2_7 : batch 2 7 = true := by decide +kernel
private theorem check2_8 : batch 2 8 = true := by decide +kernel
private theorem check2_9 : batch 2 9 = true := by decide +kernel
private theorem check2_10 : batch 2 10 = true := by decide +kernel
private theorem check2_11 : batch 2 11 = true := by decide +kernel
private theorem check2_12 : batch 2 12 = true := by decide +kernel
private theorem check2_13 : batch 2 13 = true := by decide +kernel
private theorem check2_14 : batch 2 14 = true := by decide +kernel
private theorem check2_15 : batch 2 15 = true := by decide +kernel
private theorem check2_16 : batch 2 16 = true := by decide +kernel
private theorem check2_17 : batch 2 17 = true := by decide +kernel
private theorem check2_18 : batch 2 18 = true := by decide +kernel
private theorem check2_19 : batch 2 19 = true := by decide +kernel
private theorem check2_20 : batch 2 20 = true := by decide +kernel
private theorem check2_21 : batch 2 21 = true := by decide +kernel
private theorem check2_22 : batch 2 22 = true := by decide +kernel
private theorem check2_23 : batch 2 23 = true := by decide +kernel
private theorem check2_24 : batch 2 24 = true := by decide +kernel
private theorem check2_25 : batch 2 25 = true := by decide +kernel
private theorem check2_26 : batch 2 26 = true := by decide +kernel
private theorem check2_27 : batch 2 27 = true := by decide +kernel
private theorem check2_28 : batch 2 28 = true := by decide +kernel
private theorem check2_29 : batch 2 29 = true := by decide +kernel
private theorem check2_30 : batch 2 30 = true := by decide +kernel
private theorem check2_31 : batch 2 31 = true := by decide +kernel
private theorem check2_32 : batch 2 32 = true := by decide +kernel
private theorem check2_33 : batch 2 33 = true := by decide +kernel
private theorem check2_34 : batch 2 34 = true := by decide +kernel

private theorem block2 (b : ℕ) (hb : b < 35) : batch 2 b = true := by
  interval_cases b
  · exact check2_0
  · exact check2_1
  · exact check2_2
  · exact check2_3
  · exact check2_4
  · exact check2_5
  · exact check2_6
  · exact check2_7
  · exact check2_8
  · exact check2_9
  · exact check2_10
  · exact check2_11
  · exact check2_12
  · exact check2_13
  · exact check2_14
  · exact check2_15
  · exact check2_16
  · exact check2_17
  · exact check2_18
  · exact check2_19
  · exact check2_20
  · exact check2_21
  · exact check2_22
  · exact check2_23
  · exact check2_24
  · exact check2_25
  · exact check2_26
  · exact check2_27
  · exact check2_28
  · exact check2_29
  · exact check2_30
  · exact check2_31
  · exact check2_32
  · exact check2_33
  · exact check2_34

private theorem check3_0 : batch 3 0 = true := by decide +kernel
private theorem check3_1 : batch 3 1 = true := by decide +kernel
private theorem check3_2 : batch 3 2 = true := by decide +kernel
private theorem check3_3 : batch 3 3 = true := by decide +kernel
private theorem check3_4 : batch 3 4 = true := by decide +kernel
private theorem check3_5 : batch 3 5 = true := by decide +kernel
private theorem check3_6 : batch 3 6 = true := by decide +kernel
private theorem check3_7 : batch 3 7 = true := by decide +kernel
private theorem check3_8 : batch 3 8 = true := by decide +kernel
private theorem check3_9 : batch 3 9 = true := by decide +kernel
private theorem check3_10 : batch 3 10 = true := by decide +kernel
private theorem check3_11 : batch 3 11 = true := by decide +kernel
private theorem check3_12 : batch 3 12 = true := by decide +kernel
private theorem check3_13 : batch 3 13 = true := by decide +kernel
private theorem check3_14 : batch 3 14 = true := by decide +kernel
private theorem check3_15 : batch 3 15 = true := by decide +kernel
private theorem check3_16 : batch 3 16 = true := by decide +kernel
private theorem check3_17 : batch 3 17 = true := by decide +kernel
private theorem check3_18 : batch 3 18 = true := by decide +kernel
private theorem check3_19 : batch 3 19 = true := by decide +kernel
private theorem check3_20 : batch 3 20 = true := by decide +kernel
private theorem check3_21 : batch 3 21 = true := by decide +kernel
private theorem check3_22 : batch 3 22 = true := by decide +kernel
private theorem check3_23 : batch 3 23 = true := by decide +kernel
private theorem check3_24 : batch 3 24 = true := by decide +kernel
private theorem check3_25 : batch 3 25 = true := by decide +kernel
private theorem check3_26 : batch 3 26 = true := by decide +kernel
private theorem check3_27 : batch 3 27 = true := by decide +kernel
private theorem check3_28 : batch 3 28 = true := by decide +kernel
private theorem check3_29 : batch 3 29 = true := by decide +kernel
private theorem check3_30 : batch 3 30 = true := by decide +kernel
private theorem check3_31 : batch 3 31 = true := by decide +kernel
private theorem check3_32 : batch 3 32 = true := by decide +kernel
private theorem check3_33 : batch 3 33 = true := by decide +kernel
private theorem check3_34 : batch 3 34 = true := by decide +kernel

private theorem block3 (b : ℕ) (hb : b < 35) : batch 3 b = true := by
  interval_cases b
  · exact check3_0
  · exact check3_1
  · exact check3_2
  · exact check3_3
  · exact check3_4
  · exact check3_5
  · exact check3_6
  · exact check3_7
  · exact check3_8
  · exact check3_9
  · exact check3_10
  · exact check3_11
  · exact check3_12
  · exact check3_13
  · exact check3_14
  · exact check3_15
  · exact check3_16
  · exact check3_17
  · exact check3_18
  · exact check3_19
  · exact check3_20
  · exact check3_21
  · exact check3_22
  · exact check3_23
  · exact check3_24
  · exact check3_25
  · exact check3_26
  · exact check3_27
  · exact check3_28
  · exact check3_29
  · exact check3_30
  · exact check3_31
  · exact check3_32
  · exact check3_33
  · exact check3_34

private theorem allBatches (q : ℕ) (hq : q < 4) (b : ℕ) (hb : b < 35) : batch q b = true := by
  interval_cases q
  · exact block0 b hb
  · exact block1 b hb
  · exact block2 b hb
  · exact block3 b hb

theorem allNodes (q : ℕ) (hq : q < 4) (i : ℕ) (hi : i < 350) : book.nodeOK q i = true := by
  have h := allBatches q hq (i / 10) (by omega)
  unfold batch at h
  have ht := List.all_eq_true.mp h (i % 10) (List.mem_range.mpr (by omega))
  change book.nodeOK q (10 * (i / 10) + i % 10) = true at ht
  rwa [show 10 * (i / 10) + i % 10 = i by omega] at ht

end LihWang.WX02.SixReplay.Reduction
end
