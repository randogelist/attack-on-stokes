import LihWang.WX02.Spine.TableTests

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem g3_0 : genOK 3 0 = true := by decide +kernel
private theorem g3_1 : genOK 3 1 = true := by decide +kernel
private theorem g3_2 : genOK 3 2 = true := by decide +kernel
private theorem g3_3 : genOK 3 3 = true := by decide +kernel
private theorem g3_4 : genOK 3 4 = true := by decide +kernel
private theorem g3_5 : genOK 3 5 = true := by decide +kernel
private theorem g3_6 : genOK 3 6 = true := by decide +kernel
private theorem g3_7 : genOK 3 7 = true := by decide +kernel
private theorem g3_8 : genOK 3 8 = true := by decide +kernel
private theorem g3_9 : genOK 3 9 = true := by decide +kernel
private theorem g3_10 : genOK 3 10 = true := by decide +kernel
private theorem g3_11 : genOK 3 11 = true := by decide +kernel
private theorem g3_12 : genOK 3 12 = true := by decide +kernel
private theorem g3_13 : genOK 3 13 = true := by decide +kernel
private theorem g3_14 : genOK 3 14 = true := by decide +kernel
private theorem g3_15 : genOK 3 15 = true := by decide +kernel
private theorem g3_16 : genOK 3 16 = true := by decide +kernel
private theorem g3_17 : genOK 3 17 = true := by decide +kernel
private theorem g3_18 : genOK 3 18 = true := by decide +kernel
private theorem g3_19 : genOK 3 19 = true := by decide +kernel
private theorem g3_21 : genOK 3 21 = true := by decide +kernel
private theorem g3_22 : genOK 3 22 = true := by decide +kernel
private theorem g3_23 : genOK 3 23 = true := by decide +kernel
private theorem g3_24 : genOK 3 24 = true := by decide +kernel
private theorem g3_26 : genOK 3 26 = true := by decide +kernel
private theorem g3_27 : genOK 3 27 = true := by decide +kernel
private theorem g3_28 : genOK 3 28 = true := by decide +kernel
private theorem g3_29 : genOK 3 29 = true := by decide +kernel
private theorem g3_30 : genOK 3 30 = true := by decide +kernel
private theorem g3_32 : genOK 3 32 = true := by decide +kernel
private theorem g3_33 : genOK 3 33 = true := by decide +kernel
private theorem g3_34 : genOK 3 34 = true := by decide +kernel
private theorem g3_35 : genOK 3 35 = true := by decide +kernel
private theorem g3_36 : genOK 3 36 = true := by decide +kernel
private theorem g3_37 : genOK 3 37 = true := by decide +kernel
private theorem g3_38 : genOK 3 38 = true := by decide +kernel
private theorem g3_39 : genOK 3 39 = true := by decide +kernel
private theorem g3_40 : genOK 3 40 = true := by decide +kernel
private theorem g3_41 : genOK 3 41 = true := by decide +kernel
private theorem g3_42 : genOK 3 42 = true := by decide +kernel
private theorem g3_43 : genOK 3 43 = true := by decide +kernel
private theorem g3_45 : genOK 3 45 = true := by decide +kernel
private theorem g3_46 : genOK 3 46 = true := by decide +kernel
private theorem g3_47 : genOK 3 47 = true := by decide +kernel
private theorem g3_48 : genOK 3 48 = true := by decide +kernel
private theorem g3_49 : genOK 3 49 = true := by decide +kernel
private theorem g3_50 : genOK 3 50 = true := by decide +kernel
private theorem g3_51 : genOK 3 51 = true := by decide +kernel
private theorem g3_52 : genOK 3 52 = true := by decide +kernel
private theorem g3_53 : genOK 3 53 = true := by decide +kernel
private theorem g3_54 : genOK 3 54 = true := by decide +kernel
private theorem g3_55 : genOK 3 55 = true := by decide +kernel
private theorem g3_56 : genOK 3 56 = true := by decide +kernel
private theorem g3_57 : genOK 3 57 = true := by decide +kernel
private theorem g3_58 : genOK 3 58 = true := by decide +kernel
private theorem g3_59 : genOK 3 59 = true := by decide +kernel
private theorem g3_60 : genOK 3 60 = true := by decide +kernel
private theorem g3_61 : genOK 3 61 = true := by decide +kernel
private theorem g3_62 : genOK 3 62 = true := by decide +kernel
private theorem g3_63 : genOK 3 63 = true := by decide +kernel
private theorem g3_64 : genOK 3 64 = true := by decide +kernel
private theorem g3_65 : genOK 3 65 = true := by decide +kernel
private theorem g3_66 : genOK 3 66 = true := by decide +kernel
private theorem g3_67 : genOK 3 67 = true := by decide +kernel
private theorem g3_68 : genOK 3 68 = true := by decide +kernel
private theorem g3_69 : genOK 3 69 = true := by decide +kernel
private theorem g3_70 : genOK 3 70 = true := by decide +kernel
private theorem g3_71 : genOK 3 71 = true := by decide +kernel
private theorem g3_73 : genOK 3 73 = true := by decide +kernel
private theorem g3_74 : genOK 3 74 = true := by decide +kernel
private theorem g3_75 : genOK 3 75 = true := by decide +kernel
private theorem g3_76 : genOK 3 76 = true := by decide +kernel
private theorem g3_77 : genOK 3 77 = true := by decide +kernel
private theorem g3_79 : genOK 3 79 = true := by decide +kernel
private theorem g3_80 : genOK 3 80 = true := by decide +kernel
private theorem g3_81 : genOK 3 81 = true := by decide +kernel
private theorem g3_84 : genOK 3 84 = true := by decide +kernel
private theorem g3_85 : genOK 3 85 = true := by decide +kernel

theorem columns3 : (usedGenerators 3).all (genOK 3) = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,73,74,75,76,77,79,80,81,84,85] : List ℕ).all (genOK 3) = true
  refine consOK (f := genOK 3) g3_0 ?_
  refine consOK (f := genOK 3) g3_1 ?_
  refine consOK (f := genOK 3) g3_2 ?_
  refine consOK (f := genOK 3) g3_3 ?_
  refine consOK (f := genOK 3) g3_4 ?_
  refine consOK (f := genOK 3) g3_5 ?_
  refine consOK (f := genOK 3) g3_6 ?_
  refine consOK (f := genOK 3) g3_7 ?_
  refine consOK (f := genOK 3) g3_8 ?_
  refine consOK (f := genOK 3) g3_9 ?_
  refine consOK (f := genOK 3) g3_10 ?_
  refine consOK (f := genOK 3) g3_11 ?_
  refine consOK (f := genOK 3) g3_12 ?_
  refine consOK (f := genOK 3) g3_13 ?_
  refine consOK (f := genOK 3) g3_14 ?_
  refine consOK (f := genOK 3) g3_15 ?_
  refine consOK (f := genOK 3) g3_16 ?_
  refine consOK (f := genOK 3) g3_17 ?_
  refine consOK (f := genOK 3) g3_18 ?_
  refine consOK (f := genOK 3) g3_19 ?_
  refine consOK (f := genOK 3) g3_21 ?_
  refine consOK (f := genOK 3) g3_22 ?_
  refine consOK (f := genOK 3) g3_23 ?_
  refine consOK (f := genOK 3) g3_24 ?_
  refine consOK (f := genOK 3) g3_26 ?_
  refine consOK (f := genOK 3) g3_27 ?_
  refine consOK (f := genOK 3) g3_28 ?_
  refine consOK (f := genOK 3) g3_29 ?_
  refine consOK (f := genOK 3) g3_30 ?_
  refine consOK (f := genOK 3) g3_32 ?_
  refine consOK (f := genOK 3) g3_33 ?_
  refine consOK (f := genOK 3) g3_34 ?_
  refine consOK (f := genOK 3) g3_35 ?_
  refine consOK (f := genOK 3) g3_36 ?_
  refine consOK (f := genOK 3) g3_37 ?_
  refine consOK (f := genOK 3) g3_38 ?_
  refine consOK (f := genOK 3) g3_39 ?_
  refine consOK (f := genOK 3) g3_40 ?_
  refine consOK (f := genOK 3) g3_41 ?_
  refine consOK (f := genOK 3) g3_42 ?_
  refine consOK (f := genOK 3) g3_43 ?_
  refine consOK (f := genOK 3) g3_45 ?_
  refine consOK (f := genOK 3) g3_46 ?_
  refine consOK (f := genOK 3) g3_47 ?_
  refine consOK (f := genOK 3) g3_48 ?_
  refine consOK (f := genOK 3) g3_49 ?_
  refine consOK (f := genOK 3) g3_50 ?_
  refine consOK (f := genOK 3) g3_51 ?_
  refine consOK (f := genOK 3) g3_52 ?_
  refine consOK (f := genOK 3) g3_53 ?_
  refine consOK (f := genOK 3) g3_54 ?_
  refine consOK (f := genOK 3) g3_55 ?_
  refine consOK (f := genOK 3) g3_56 ?_
  refine consOK (f := genOK 3) g3_57 ?_
  refine consOK (f := genOK 3) g3_58 ?_
  refine consOK (f := genOK 3) g3_59 ?_
  refine consOK (f := genOK 3) g3_60 ?_
  refine consOK (f := genOK 3) g3_61 ?_
  refine consOK (f := genOK 3) g3_62 ?_
  refine consOK (f := genOK 3) g3_63 ?_
  refine consOK (f := genOK 3) g3_64 ?_
  refine consOK (f := genOK 3) g3_65 ?_
  refine consOK (f := genOK 3) g3_66 ?_
  refine consOK (f := genOK 3) g3_67 ?_
  refine consOK (f := genOK 3) g3_68 ?_
  refine consOK (f := genOK 3) g3_69 ?_
  refine consOK (f := genOK 3) g3_70 ?_
  refine consOK (f := genOK 3) g3_71 ?_
  refine consOK (f := genOK 3) g3_73 ?_
  refine consOK (f := genOK 3) g3_74 ?_
  refine consOK (f := genOK 3) g3_75 ?_
  refine consOK (f := genOK 3) g3_76 ?_
  refine consOK (f := genOK 3) g3_77 ?_
  refine consOK (f := genOK 3) g3_79 ?_
  refine consOK (f := genOK 3) g3_80 ?_
  refine consOK (f := genOK 3) g3_81 ?_
  refine consOK (f := genOK 3) g3_84 ?_
  refine consOK (f := genOK 3) g3_85 ?_
  rfl

end LihWang.WX02.SixReplay.Reduction
end
