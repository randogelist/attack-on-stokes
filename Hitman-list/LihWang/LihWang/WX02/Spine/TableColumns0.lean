import LihWang.WX02.Spine.TableTests

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay.Reduction

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem g0_4 : genOK 0 4 = true := by decide +kernel
private theorem g0_5 : genOK 0 5 = true := by decide +kernel
private theorem g0_6 : genOK 0 6 = true := by decide +kernel
private theorem g0_7 : genOK 0 7 = true := by decide +kernel
private theorem g0_8 : genOK 0 8 = true := by decide +kernel
private theorem g0_10 : genOK 0 10 = true := by decide +kernel
private theorem g0_11 : genOK 0 11 = true := by decide +kernel
private theorem g0_12 : genOK 0 12 = true := by decide +kernel
private theorem g0_17 : genOK 0 17 = true := by decide +kernel
private theorem g0_18 : genOK 0 18 = true := by decide +kernel
private theorem g0_19 : genOK 0 19 = true := by decide +kernel
private theorem g0_21 : genOK 0 21 = true := by decide +kernel
private theorem g0_23 : genOK 0 23 = true := by decide +kernel
private theorem g0_26 : genOK 0 26 = true := by decide +kernel
private theorem g0_28 : genOK 0 28 = true := by decide +kernel
private theorem g0_30 : genOK 0 30 = true := by decide +kernel
private theorem g0_31 : genOK 0 31 = true := by decide +kernel
private theorem g0_32 : genOK 0 32 = true := by decide +kernel
private theorem g0_33 : genOK 0 33 = true := by decide +kernel
private theorem g0_34 : genOK 0 34 = true := by decide +kernel
private theorem g0_35 : genOK 0 35 = true := by decide +kernel
private theorem g0_36 : genOK 0 36 = true := by decide +kernel
private theorem g0_37 : genOK 0 37 = true := by decide +kernel
private theorem g0_38 : genOK 0 38 = true := by decide +kernel
private theorem g0_39 : genOK 0 39 = true := by decide +kernel
private theorem g0_40 : genOK 0 40 = true := by decide +kernel
private theorem g0_41 : genOK 0 41 = true := by decide +kernel
private theorem g0_43 : genOK 0 43 = true := by decide +kernel
private theorem g0_44 : genOK 0 44 = true := by decide +kernel
private theorem g0_45 : genOK 0 45 = true := by decide +kernel
private theorem g0_46 : genOK 0 46 = true := by decide +kernel
private theorem g0_47 : genOK 0 47 = true := by decide +kernel
private theorem g0_48 : genOK 0 48 = true := by decide +kernel
private theorem g0_49 : genOK 0 49 = true := by decide +kernel
private theorem g0_50 : genOK 0 50 = true := by decide +kernel
private theorem g0_51 : genOK 0 51 = true := by decide +kernel
private theorem g0_52 : genOK 0 52 = true := by decide +kernel
private theorem g0_53 : genOK 0 53 = true := by decide +kernel
private theorem g0_54 : genOK 0 54 = true := by decide +kernel
private theorem g0_55 : genOK 0 55 = true := by decide +kernel
private theorem g0_56 : genOK 0 56 = true := by decide +kernel
private theorem g0_57 : genOK 0 57 = true := by decide +kernel
private theorem g0_58 : genOK 0 58 = true := by decide +kernel
private theorem g0_59 : genOK 0 59 = true := by decide +kernel
private theorem g0_60 : genOK 0 60 = true := by decide +kernel
private theorem g0_61 : genOK 0 61 = true := by decide +kernel
private theorem g0_62 : genOK 0 62 = true := by decide +kernel
private theorem g0_63 : genOK 0 63 = true := by decide +kernel
private theorem g0_64 : genOK 0 64 = true := by decide +kernel
private theorem g0_65 : genOK 0 65 = true := by decide +kernel
private theorem g0_66 : genOK 0 66 = true := by decide +kernel
private theorem g0_68 : genOK 0 68 = true := by decide +kernel
private theorem g0_70 : genOK 0 70 = true := by decide +kernel
private theorem g0_71 : genOK 0 71 = true := by decide +kernel
private theorem g0_72 : genOK 0 72 = true := by decide +kernel
private theorem g0_73 : genOK 0 73 = true := by decide +kernel
private theorem g0_75 : genOK 0 75 = true := by decide +kernel
private theorem g0_76 : genOK 0 76 = true := by decide +kernel
private theorem g0_78 : genOK 0 78 = true := by decide +kernel
private theorem g0_81 : genOK 0 81 = true := by decide +kernel
private theorem g0_82 : genOK 0 82 = true := by decide +kernel
private theorem g0_83 : genOK 0 83 = true := by decide +kernel
private theorem g0_84 : genOK 0 84 = true := by decide +kernel

theorem columns0 : (usedGenerators 0).all (genOK 0) = true := by
  change ([4,5,6,7,8,10,11,12,17,18,19,21,23,26,28,30,31,32,33,34,35,36,37,38,39,40,41,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,68,70,71,72,73,75,76,78,81,82,83,84] : List ℕ).all (genOK 0) = true
  refine consOK (f := genOK 0) g0_4 ?_
  refine consOK (f := genOK 0) g0_5 ?_
  refine consOK (f := genOK 0) g0_6 ?_
  refine consOK (f := genOK 0) g0_7 ?_
  refine consOK (f := genOK 0) g0_8 ?_
  refine consOK (f := genOK 0) g0_10 ?_
  refine consOK (f := genOK 0) g0_11 ?_
  refine consOK (f := genOK 0) g0_12 ?_
  refine consOK (f := genOK 0) g0_17 ?_
  refine consOK (f := genOK 0) g0_18 ?_
  refine consOK (f := genOK 0) g0_19 ?_
  refine consOK (f := genOK 0) g0_21 ?_
  refine consOK (f := genOK 0) g0_23 ?_
  refine consOK (f := genOK 0) g0_26 ?_
  refine consOK (f := genOK 0) g0_28 ?_
  refine consOK (f := genOK 0) g0_30 ?_
  refine consOK (f := genOK 0) g0_31 ?_
  refine consOK (f := genOK 0) g0_32 ?_
  refine consOK (f := genOK 0) g0_33 ?_
  refine consOK (f := genOK 0) g0_34 ?_
  refine consOK (f := genOK 0) g0_35 ?_
  refine consOK (f := genOK 0) g0_36 ?_
  refine consOK (f := genOK 0) g0_37 ?_
  refine consOK (f := genOK 0) g0_38 ?_
  refine consOK (f := genOK 0) g0_39 ?_
  refine consOK (f := genOK 0) g0_40 ?_
  refine consOK (f := genOK 0) g0_41 ?_
  refine consOK (f := genOK 0) g0_43 ?_
  refine consOK (f := genOK 0) g0_44 ?_
  refine consOK (f := genOK 0) g0_45 ?_
  refine consOK (f := genOK 0) g0_46 ?_
  refine consOK (f := genOK 0) g0_47 ?_
  refine consOK (f := genOK 0) g0_48 ?_
  refine consOK (f := genOK 0) g0_49 ?_
  refine consOK (f := genOK 0) g0_50 ?_
  refine consOK (f := genOK 0) g0_51 ?_
  refine consOK (f := genOK 0) g0_52 ?_
  refine consOK (f := genOK 0) g0_53 ?_
  refine consOK (f := genOK 0) g0_54 ?_
  refine consOK (f := genOK 0) g0_55 ?_
  refine consOK (f := genOK 0) g0_56 ?_
  refine consOK (f := genOK 0) g0_57 ?_
  refine consOK (f := genOK 0) g0_58 ?_
  refine consOK (f := genOK 0) g0_59 ?_
  refine consOK (f := genOK 0) g0_60 ?_
  refine consOK (f := genOK 0) g0_61 ?_
  refine consOK (f := genOK 0) g0_62 ?_
  refine consOK (f := genOK 0) g0_63 ?_
  refine consOK (f := genOK 0) g0_64 ?_
  refine consOK (f := genOK 0) g0_65 ?_
  refine consOK (f := genOK 0) g0_66 ?_
  refine consOK (f := genOK 0) g0_68 ?_
  refine consOK (f := genOK 0) g0_70 ?_
  refine consOK (f := genOK 0) g0_71 ?_
  refine consOK (f := genOK 0) g0_72 ?_
  refine consOK (f := genOK 0) g0_73 ?_
  refine consOK (f := genOK 0) g0_75 ?_
  refine consOK (f := genOK 0) g0_76 ?_
  refine consOK (f := genOK 0) g0_78 ?_
  refine consOK (f := genOK 0) g0_81 ?_
  refine consOK (f := genOK 0) g0_82 ?_
  refine consOK (f := genOK 0) g0_83 ?_
  refine consOK (f := genOK 0) g0_84 ?_
  rfl

end LihWang.WX02.SixReplay.Reduction
end
