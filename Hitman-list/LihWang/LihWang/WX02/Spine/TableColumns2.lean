import LihWang.WX02.Spine.TableTests

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem g2_1 : genOK 2 1 = true := by decide +kernel
private theorem g2_3 : genOK 2 3 = true := by decide +kernel
private theorem g2_4 : genOK 2 4 = true := by decide +kernel
private theorem g2_8 : genOK 2 8 = true := by decide +kernel
private theorem g2_10 : genOK 2 10 = true := by decide +kernel
private theorem g2_12 : genOK 2 12 = true := by decide +kernel
private theorem g2_13 : genOK 2 13 = true := by decide +kernel
private theorem g2_14 : genOK 2 14 = true := by decide +kernel
private theorem g2_16 : genOK 2 16 = true := by decide +kernel
private theorem g2_17 : genOK 2 17 = true := by decide +kernel
private theorem g2_18 : genOK 2 18 = true := by decide +kernel
private theorem g2_19 : genOK 2 19 = true := by decide +kernel
private theorem g2_20 : genOK 2 20 = true := by decide +kernel
private theorem g2_21 : genOK 2 21 = true := by decide +kernel
private theorem g2_22 : genOK 2 22 = true := by decide +kernel
private theorem g2_23 : genOK 2 23 = true := by decide +kernel
private theorem g2_24 : genOK 2 24 = true := by decide +kernel
private theorem g2_25 : genOK 2 25 = true := by decide +kernel
private theorem g2_26 : genOK 2 26 = true := by decide +kernel
private theorem g2_28 : genOK 2 28 = true := by decide +kernel
private theorem g2_30 : genOK 2 30 = true := by decide +kernel
private theorem g2_31 : genOK 2 31 = true := by decide +kernel
private theorem g2_32 : genOK 2 32 = true := by decide +kernel
private theorem g2_35 : genOK 2 35 = true := by decide +kernel
private theorem g2_36 : genOK 2 36 = true := by decide +kernel
private theorem g2_38 : genOK 2 38 = true := by decide +kernel
private theorem g2_39 : genOK 2 39 = true := by decide +kernel
private theorem g2_40 : genOK 2 40 = true := by decide +kernel
private theorem g2_41 : genOK 2 41 = true := by decide +kernel
private theorem g2_43 : genOK 2 43 = true := by decide +kernel
private theorem g2_45 : genOK 2 45 = true := by decide +kernel
private theorem g2_46 : genOK 2 46 = true := by decide +kernel
private theorem g2_48 : genOK 2 48 = true := by decide +kernel
private theorem g2_49 : genOK 2 49 = true := by decide +kernel
private theorem g2_50 : genOK 2 50 = true := by decide +kernel
private theorem g2_51 : genOK 2 51 = true := by decide +kernel
private theorem g2_52 : genOK 2 52 = true := by decide +kernel
private theorem g2_53 : genOK 2 53 = true := by decide +kernel
private theorem g2_54 : genOK 2 54 = true := by decide +kernel
private theorem g2_55 : genOK 2 55 = true := by decide +kernel
private theorem g2_56 : genOK 2 56 = true := by decide +kernel
private theorem g2_57 : genOK 2 57 = true := by decide +kernel
private theorem g2_58 : genOK 2 58 = true := by decide +kernel
private theorem g2_59 : genOK 2 59 = true := by decide +kernel
private theorem g2_60 : genOK 2 60 = true := by decide +kernel
private theorem g2_61 : genOK 2 61 = true := by decide +kernel
private theorem g2_62 : genOK 2 62 = true := by decide +kernel
private theorem g2_64 : genOK 2 64 = true := by decide +kernel
private theorem g2_65 : genOK 2 65 = true := by decide +kernel
private theorem g2_66 : genOK 2 66 = true := by decide +kernel
private theorem g2_68 : genOK 2 68 = true := by decide +kernel
private theorem g2_71 : genOK 2 71 = true := by decide +kernel
private theorem g2_74 : genOK 2 74 = true := by decide +kernel
private theorem g2_75 : genOK 2 75 = true := by decide +kernel
private theorem g2_81 : genOK 2 81 = true := by decide +kernel
private theorem g2_84 : genOK 2 84 = true := by decide +kernel

theorem columns2 : (usedGenerators 2).all (genOK 2) = true := by
  change ([1,3,4,8,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,28,30,31,32,35,36,38,39,40,41,43,45,46,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,64,65,66,68,71,74,75,81,84] : List ℕ).all (genOK 2) = true
  refine consOK (f := genOK 2) g2_1 ?_
  refine consOK (f := genOK 2) g2_3 ?_
  refine consOK (f := genOK 2) g2_4 ?_
  refine consOK (f := genOK 2) g2_8 ?_
  refine consOK (f := genOK 2) g2_10 ?_
  refine consOK (f := genOK 2) g2_12 ?_
  refine consOK (f := genOK 2) g2_13 ?_
  refine consOK (f := genOK 2) g2_14 ?_
  refine consOK (f := genOK 2) g2_16 ?_
  refine consOK (f := genOK 2) g2_17 ?_
  refine consOK (f := genOK 2) g2_18 ?_
  refine consOK (f := genOK 2) g2_19 ?_
  refine consOK (f := genOK 2) g2_20 ?_
  refine consOK (f := genOK 2) g2_21 ?_
  refine consOK (f := genOK 2) g2_22 ?_
  refine consOK (f := genOK 2) g2_23 ?_
  refine consOK (f := genOK 2) g2_24 ?_
  refine consOK (f := genOK 2) g2_25 ?_
  refine consOK (f := genOK 2) g2_26 ?_
  refine consOK (f := genOK 2) g2_28 ?_
  refine consOK (f := genOK 2) g2_30 ?_
  refine consOK (f := genOK 2) g2_31 ?_
  refine consOK (f := genOK 2) g2_32 ?_
  refine consOK (f := genOK 2) g2_35 ?_
  refine consOK (f := genOK 2) g2_36 ?_
  refine consOK (f := genOK 2) g2_38 ?_
  refine consOK (f := genOK 2) g2_39 ?_
  refine consOK (f := genOK 2) g2_40 ?_
  refine consOK (f := genOK 2) g2_41 ?_
  refine consOK (f := genOK 2) g2_43 ?_
  refine consOK (f := genOK 2) g2_45 ?_
  refine consOK (f := genOK 2) g2_46 ?_
  refine consOK (f := genOK 2) g2_48 ?_
  refine consOK (f := genOK 2) g2_49 ?_
  refine consOK (f := genOK 2) g2_50 ?_
  refine consOK (f := genOK 2) g2_51 ?_
  refine consOK (f := genOK 2) g2_52 ?_
  refine consOK (f := genOK 2) g2_53 ?_
  refine consOK (f := genOK 2) g2_54 ?_
  refine consOK (f := genOK 2) g2_55 ?_
  refine consOK (f := genOK 2) g2_56 ?_
  refine consOK (f := genOK 2) g2_57 ?_
  refine consOK (f := genOK 2) g2_58 ?_
  refine consOK (f := genOK 2) g2_59 ?_
  refine consOK (f := genOK 2) g2_60 ?_
  refine consOK (f := genOK 2) g2_61 ?_
  refine consOK (f := genOK 2) g2_62 ?_
  refine consOK (f := genOK 2) g2_64 ?_
  refine consOK (f := genOK 2) g2_65 ?_
  refine consOK (f := genOK 2) g2_66 ?_
  refine consOK (f := genOK 2) g2_68 ?_
  refine consOK (f := genOK 2) g2_71 ?_
  refine consOK (f := genOK 2) g2_74 ?_
  refine consOK (f := genOK 2) g2_75 ?_
  refine consOK (f := genOK 2) g2_81 ?_
  refine consOK (f := genOK 2) g2_84 ?_
  rfl

end LihWang.WX02.SixReplay.Reduction
end
