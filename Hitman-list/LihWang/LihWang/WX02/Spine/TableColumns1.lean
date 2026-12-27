import LihWang.WX02.Spine.TableTests

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem g1_1 : genOK 1 1 = true := by decide +kernel
private theorem g1_3 : genOK 1 3 = true := by decide +kernel
private theorem g1_4 : genOK 1 4 = true := by decide +kernel
private theorem g1_6 : genOK 1 6 = true := by decide +kernel
private theorem g1_8 : genOK 1 8 = true := by decide +kernel
private theorem g1_10 : genOK 1 10 = true := by decide +kernel
private theorem g1_12 : genOK 1 12 = true := by decide +kernel
private theorem g1_14 : genOK 1 14 = true := by decide +kernel
private theorem g1_17 : genOK 1 17 = true := by decide +kernel
private theorem g1_18 : genOK 1 18 = true := by decide +kernel
private theorem g1_19 : genOK 1 19 = true := by decide +kernel
private theorem g1_21 : genOK 1 21 = true := by decide +kernel
private theorem g1_22 : genOK 1 22 = true := by decide +kernel
private theorem g1_23 : genOK 1 23 = true := by decide +kernel
private theorem g1_26 : genOK 1 26 = true := by decide +kernel
private theorem g1_30 : genOK 1 30 = true := by decide +kernel
private theorem g1_31 : genOK 1 31 = true := by decide +kernel
private theorem g1_34 : genOK 1 34 = true := by decide +kernel
private theorem g1_35 : genOK 1 35 = true := by decide +kernel
private theorem g1_36 : genOK 1 36 = true := by decide +kernel
private theorem g1_37 : genOK 1 37 = true := by decide +kernel
private theorem g1_38 : genOK 1 38 = true := by decide +kernel
private theorem g1_39 : genOK 1 39 = true := by decide +kernel
private theorem g1_40 : genOK 1 40 = true := by decide +kernel
private theorem g1_41 : genOK 1 41 = true := by decide +kernel
private theorem g1_43 : genOK 1 43 = true := by decide +kernel
private theorem g1_45 : genOK 1 45 = true := by decide +kernel
private theorem g1_46 : genOK 1 46 = true := by decide +kernel
private theorem g1_48 : genOK 1 48 = true := by decide +kernel
private theorem g1_49 : genOK 1 49 = true := by decide +kernel
private theorem g1_50 : genOK 1 50 = true := by decide +kernel
private theorem g1_51 : genOK 1 51 = true := by decide +kernel
private theorem g1_52 : genOK 1 52 = true := by decide +kernel
private theorem g1_53 : genOK 1 53 = true := by decide +kernel
private theorem g1_56 : genOK 1 56 = true := by decide +kernel
private theorem g1_57 : genOK 1 57 = true := by decide +kernel
private theorem g1_58 : genOK 1 58 = true := by decide +kernel
private theorem g1_59 : genOK 1 59 = true := by decide +kernel
private theorem g1_60 : genOK 1 60 = true := by decide +kernel
private theorem g1_61 : genOK 1 61 = true := by decide +kernel
private theorem g1_62 : genOK 1 62 = true := by decide +kernel
private theorem g1_63 : genOK 1 63 = true := by decide +kernel
private theorem g1_64 : genOK 1 64 = true := by decide +kernel
private theorem g1_65 : genOK 1 65 = true := by decide +kernel
private theorem g1_66 : genOK 1 66 = true := by decide +kernel
private theorem g1_68 : genOK 1 68 = true := by decide +kernel
private theorem g1_71 : genOK 1 71 = true := by decide +kernel
private theorem g1_73 : genOK 1 73 = true := by decide +kernel
private theorem g1_74 : genOK 1 74 = true := by decide +kernel
private theorem g1_75 : genOK 1 75 = true := by decide +kernel
private theorem g1_76 : genOK 1 76 = true := by decide +kernel
private theorem g1_81 : genOK 1 81 = true := by decide +kernel
private theorem g1_84 : genOK 1 84 = true := by decide +kernel

theorem columns1 : (usedGenerators 1).all (genOK 1) = true := by
  change ([1,3,4,6,8,10,12,14,17,18,19,21,22,23,26,30,31,34,35,36,37,38,39,40,41,43,45,46,48,49,50,51,52,53,56,57,58,59,60,61,62,63,64,65,66,68,71,73,74,75,76,81,84] : List ℕ).all (genOK 1) = true
  refine consOK (f := genOK 1) g1_1 ?_
  refine consOK (f := genOK 1) g1_3 ?_
  refine consOK (f := genOK 1) g1_4 ?_
  refine consOK (f := genOK 1) g1_6 ?_
  refine consOK (f := genOK 1) g1_8 ?_
  refine consOK (f := genOK 1) g1_10 ?_
  refine consOK (f := genOK 1) g1_12 ?_
  refine consOK (f := genOK 1) g1_14 ?_
  refine consOK (f := genOK 1) g1_17 ?_
  refine consOK (f := genOK 1) g1_18 ?_
  refine consOK (f := genOK 1) g1_19 ?_
  refine consOK (f := genOK 1) g1_21 ?_
  refine consOK (f := genOK 1) g1_22 ?_
  refine consOK (f := genOK 1) g1_23 ?_
  refine consOK (f := genOK 1) g1_26 ?_
  refine consOK (f := genOK 1) g1_30 ?_
  refine consOK (f := genOK 1) g1_31 ?_
  refine consOK (f := genOK 1) g1_34 ?_
  refine consOK (f := genOK 1) g1_35 ?_
  refine consOK (f := genOK 1) g1_36 ?_
  refine consOK (f := genOK 1) g1_37 ?_
  refine consOK (f := genOK 1) g1_38 ?_
  refine consOK (f := genOK 1) g1_39 ?_
  refine consOK (f := genOK 1) g1_40 ?_
  refine consOK (f := genOK 1) g1_41 ?_
  refine consOK (f := genOK 1) g1_43 ?_
  refine consOK (f := genOK 1) g1_45 ?_
  refine consOK (f := genOK 1) g1_46 ?_
  refine consOK (f := genOK 1) g1_48 ?_
  refine consOK (f := genOK 1) g1_49 ?_
  refine consOK (f := genOK 1) g1_50 ?_
  refine consOK (f := genOK 1) g1_51 ?_
  refine consOK (f := genOK 1) g1_52 ?_
  refine consOK (f := genOK 1) g1_53 ?_
  refine consOK (f := genOK 1) g1_56 ?_
  refine consOK (f := genOK 1) g1_57 ?_
  refine consOK (f := genOK 1) g1_58 ?_
  refine consOK (f := genOK 1) g1_59 ?_
  refine consOK (f := genOK 1) g1_60 ?_
  refine consOK (f := genOK 1) g1_61 ?_
  refine consOK (f := genOK 1) g1_62 ?_
  refine consOK (f := genOK 1) g1_63 ?_
  refine consOK (f := genOK 1) g1_64 ?_
  refine consOK (f := genOK 1) g1_65 ?_
  refine consOK (f := genOK 1) g1_66 ?_
  refine consOK (f := genOK 1) g1_68 ?_
  refine consOK (f := genOK 1) g1_71 ?_
  refine consOK (f := genOK 1) g1_73 ?_
  refine consOK (f := genOK 1) g1_74 ?_
  refine consOK (f := genOK 1) g1_75 ?_
  refine consOK (f := genOK 1) g1_76 ?_
  refine consOK (f := genOK 1) g1_81 ?_
  refine consOK (f := genOK 1) g1_84 ?_
  rfl

end LihWang.WX02.SixReplay.Reduction
end
