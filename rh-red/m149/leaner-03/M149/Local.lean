import M149.Rules
namespace M149
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
-- printer
theorem m0 :
  R 0 Z (P false Z) ⟶*
  R 22 (P false (P true (P false (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))) (P true (P true (P false (P true (P false (P true Z)))))) := by
  apply tR0_0; apply blankL; apply tL1_0; apply blankL; apply tL2_0; apply blankL
  apply tL3_0; apply blankL; apply tL4_0; apply blankL; apply tL5_0; apply blankL
  apply tL6_0; apply blankL; apply tL7_0; apply blankL; apply tL8_0; apply blankL
  apply tL9_0; apply blankL; apply tL10_0; apply blankL; apply tL11_0; apply blankL
  apply tL12_0; apply blankL; apply tL13_0; apply blankL; apply tL14_0; apply blankL
  apply tL15_0; apply blankL; apply tL16_0; apply blankL; apply tL17_0; apply blankL
  apply tL18_0; apply blankL; apply tL19_0; apply blankL; apply tL20_0; apply blankL
  apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
  apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
  apply tR24_1; apply tR24_0; apply tR23_1; apply tR23_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- inside diagonal
theorem m1 (vN vQ : Nat) :
  R 22 (P false (P true (P false (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))) (P true (P true (S true vN (P false (P true (S true vQ (P false (P true Z)))))))) ⟶*
  R 0 (P false (P true (P false (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))) (P true (S true vN (P false (P true (P true (S true vQ (P false (P true Z)))))))) := by
  apply tR22_1; apply tR28_1; apply sR35_1; apply tR35_0; apply swapL; apply tL34_1
  apply tR34_0; apply tL33_0; apply sL32_1; apply tL32_1; apply tL32_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- new diagonal
theorem m2 (vQ : Nat) :
  R 22 (P false (P true (P false (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))) (P true (P false (P true (S true vQ (P false (P true Z)))))) ⟶*
  R 0 (P false (P true (P false (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))) (P true (P true (S true vQ (P false (P true (P true (P false (P true Z)))))))) := by
  apply tR22_1; apply tR28_0; apply tR17_1; apply sR17_1; apply tR17_0; apply swapL
  apply tL18_1; apply tR31_1; apply tR31_1; apply blankR; apply tR31_0; apply blankR
  apply tR29_0; apply tL30_0; apply tL33_1; apply tL33_1; apply tL33_0; apply sL32_1
  apply tL32_1; apply tL32_1; apply tL32_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- prep done
theorem m3 (vR vX vY vA vH vQ vP : Nat) :
  R 0 (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))) (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))) ⟶*
  R 40 Z (P true (S true vR (P false (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))))))) := by
  apply tR0_1; apply tR36_0; apply tL37_1; apply tL37_0; apply swapL; apply tL38_1
  apply sL37_1; apply tL37_0; apply swapL; apply tL38_1; apply sL37_1; apply tL37_0
  apply swapL; apply tL38_1; apply sL37_1; apply tL37_0; apply swapL; apply tL38_1
  apply sL37_1; apply tL37_0; apply swapL; apply tL38_1; apply sL37_1; apply blankL
  apply tL37_0; apply blankL; apply tL38_0; apply tR39_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- n to h
theorem m4 (vR vX vY vA vH vN vQ vP : Nat) :
  R 0 (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))) (P true (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))) ⟶*
  R 29 (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))) (P true (S true vP Z)) := by
  apply tR0_1; apply tR36_1; apply tL41_1; apply tL41_0; apply tR42_0; apply tR43_1
  apply sR43_1; apply tR43_0; apply tR31_1; apply sR31_1; apply tR31_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- prep p++
theorem m5 (vR vX vY vA vH vN vQ vP : Nat) :
  R 29 (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true (S true vP Z)) ⟶*
  R 0 (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))) (P true (S true vN (P false (P true (S true vQ (P false (P true (P true (S true vP Z))))))))) := by
  apply tR29_1; apply sR29_1; apply blankR; apply tR29_0; apply sL30_1; apply tL30_1
  apply tL30_0; apply sL33_1; apply tL33_1; apply tL33_0; apply sL32_1; apply tL32_1
  apply tL32_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- ordinary
theorem m6 (vR vX vY vA vH vN vQ vP : Nat) :
  R 40 Z (P true (P true (S true vR (P false (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))))))))) ⟶*
  R 49 (S true vQ (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))) (P true (P false (P true (S true vP Z)))) := by
  apply tR40_1; apply tR44_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply blankR; apply tR46_0; apply swapL
  apply tL45_1; apply tR45_0; apply blankR; apply tR47_0; apply tL48_1; apply tL48_0
  apply sL50_1; apply tL50_1; apply tL50_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- last pass
theorem m7 (vX vY vA vH vN vQ vP : Nat) :
  R 40 Z (P true (P false (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))))))) ⟶*
  R 2 (S true vX (P false (P true Z))) (P true (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))))))))) := by
  apply tR40_1; apply tR44_0; apply tR1_1; apply sR1_1; apply tR1_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- save
theorem m8 (vX vA vH vN vQ vP : Nat) :
  R 2 (S true vX (P false (P true Z))) (P true (P false (P true (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))) ⟶*
  R 7 (S true vH (P false (S true vA (P true (P false (S true vX (P true (P true (P false (P true (P true (P false (P true Z))))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))) := by
  apply tR2_1; apply tR51_0; apply tL52_1; apply sL52_1; apply tL52_0; apply swapR
  apply tR5_1; apply tL53_1; apply tL53_1; apply blankL; apply tL53_0; apply blankL
  apply tL54_0; apply tR55_0; apply tR59_1; apply tR59_1; apply tR59_0; apply sR58_1
  apply tR58_1; apply tR58_1; apply tR58_0; apply tR57_1; apply sR57_1; apply tR57_0
  apply tR56_1; apply sR56_1; apply tR56_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- double done
theorem m9 (vR vX vY vA vN vQ vP : Nat) :
  R 7 (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))) ⟶*
  R 8 (S true vP (P false (S true vQ (P true (P false (S true vN (P true (P false (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true Z) := by
  apply tR7_1; apply tL60_0; apply tR61_1; apply tR61_0; apply tR62_1; apply sR61_1
  apply tR61_0; apply tR62_1; apply sR61_1; apply tR61_0; apply tR62_1; apply sR61_1
  apply blankR; apply tR61_0; apply blankR; apply tR62_0; apply tL63_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- double h to n
theorem m10 (vR vX vY vA vH vN vQ vP : Nat) :
  R 7 (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))) ⟶*
  R 65 (P false (S true vQ (P true (P false (S true vN (P true (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))) (P true (S true vP Z)) := by
  apply tR7_1; apply swapL; apply tL60_1; apply tR64_1; apply tR64_0; apply tR67_1
  apply sR67_1; apply tR67_0; apply tR66_1; apply sR66_1; apply tR66_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- double p++
theorem m11 (vR vX vY vA vH vN vQ vP : Nat) :
  R 65 (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true (S true vP Z)) ⟶*
  R 7 (S true vH (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (P true (S true vP Z))))))))))) := by
  apply tR65_1; apply sR65_1; apply blankR; apply tR65_0; apply sL108_1; apply tL108_1
  apply tL108_0; apply sL107_1; apply tL107_1; apply tL107_0; apply sL6_1; apply tL6_1
  apply tL6_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- bound done
theorem m12 (vR vX vY vA vH vN vQ : Nat) :
  R 8 (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true Z) ⟶*
  R 79 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true Z))))))))))))) := by
  apply tR8_1; apply tL105_0; apply sL103_1; apply tL103_1; apply tL103_0; apply sL102_1
  apply tL102_1; apply tL102_0; apply sL101_1; apply tL101_1; apply tL101_0; apply sL100_1
  apply tL100_1; apply tL100_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- p--
theorem m13 (vR vX vY vA vH vN vQ vP : Nat) :
  R 8 (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))))) (P true Z) ⟶*
  R 16 (S true vN (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))) (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))) := by
  apply tR8_1; apply swapL; apply tL105_1; apply tR83_1; apply tL106_1; apply sL106_1
  apply tL106_0; apply sL15_1; apply tL15_1; apply tL15_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- add done
theorem m14 (vR vX vY vA vH vQ vP : Nat) :
  R 16 (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))) (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))) ⟶*
  R 13 (S true vH (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))) (P true (P false (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))))) := by
  apply tR16_1; apply tL12_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- add n to h
theorem m15 (vR vX vY vA vH vN vQ vP : Nat) :
  R 16 (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))) (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))) ⟶*
  R 127 (S true vA (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))) (P true (P false (P true (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))) := by
  apply tR16_1; apply swapL; apply tL12_1; apply sL126_1; apply tL126_0; apply swapR
  apply tR125_1; apply tL125_0; apply sL128_1; apply tL128_1; apply tL128_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- a++
theorem m16 (vR vX vY vA vH vN vQ vP : Nat) :
  R 127 (S true vA (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))) ⟶*
  R 16 (S true vN (P false (S true vH (P true (P false (S true vA (P true (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))) (P true (P false (P true (S true vQ (P false (P true (S true vP Z))))))) := by
  apply tR127_1; apply tR127_0; apply tR140_1; apply sR127_1; apply tR127_0; apply tR140_1
  apply sR127_1; apply tR127_0; apply tR140_1; apply sR127_1; apply tR127_0; apply tR140_1
  apply sR127_1; apply blankR; apply tR127_0; apply blankR; apply tR140_0; apply tL106_1
  apply sL106_1; apply tL106_0; apply tL15_1; apply sL15_1; apply tL15_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- restored
theorem m17 (vR vX vY vA vN vQ vP : Nat) :
  R 13 (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))) ⟶*
  R 8 (S true vP (P false (S true vQ (P true (P false (S true vN (P true (P false (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true Z) := by
  apply tR13_1; apply tL109_0; apply tR61_1; apply tR61_0; apply tR62_1; apply sR61_1
  apply tR61_0; apply tR62_1; apply sR61_1; apply tR61_0; apply tR62_1; apply sR61_1
  apply blankR; apply tR61_0; apply blankR; apply tR62_0; apply tL63_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- restore h to n
theorem m18 (vR vX vY vA vH vN vQ vP : Nat) :
  R 13 (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))) (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))) ⟶*
  R 13 (S true vH (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))) (P true (P false (P true (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))) := by
  apply tR13_1; apply swapL; apply tL109_1; apply tR11_1; apply tR11_0; apply tL12_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- pass done
theorem m19 (vR vX vY vH vN vQ vP : Nat) :
  R 79 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))) ⟶*
  R 121 (S true vP (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true Z) := by
  apply tR79_1; apply tR119_0; apply tR124_1; apply sR124_1; apply tR124_0; apply tR123_1
  apply sR123_1; apply tR123_0; apply tR122_1; apply sR122_1; apply tR122_0; apply tR120_1
  apply sR120_1; apply blankR; apply tR120_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- next candidate
theorem m20 (vR vX vY vA vH vN vQ vP : Nat) :
  R 79 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))))) ⟶*
  R 49 (S true vQ (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))) (P true (P false (P true (S true vP Z)))) := by
  apply tR79_1; apply tR119_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply blankR; apply tR46_0; apply swapL
  apply tL45_1; apply tR45_0; apply blankR; apply tR47_0; apply tL48_1; apply tL48_0
  apply sL50_1; apply tL50_1; apply tL50_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- setup exit
theorem m21 (vR vX vY vA vH vQ vP : Nat) :
  R 77 (S true vP (P true (P false (S true vQ (P true (P false (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))) (P true Z) ⟶*
  R 13 (S true vH (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))) (P true (P false (P true (P false (P true (S true vQ (P false (P true (P true (S true vP Z)))))))))) := by
  apply tR77_1; apply sL77_1; apply tL77_1; apply tL77_0; apply sL76_1; apply tL76_1
  apply tL76_0; apply tL14_1; apply tL70_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- candidate exit
theorem m22 (vR vX vY vA vN vQ vP : Nat) :
  R 77 (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P true (P false (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))))) (P true Z) ⟶*
  R 23 (P false (S true vQ (P true (P false (S true vN (P true (P true (P false (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))) (P true (P true (S true vP Z))) := by
  apply tR77_1; apply sL77_1; apply tL77_1; apply tL77_0; apply sL76_1; apply tL76_1
  apply tL76_0; apply swapL; apply tL14_1; apply swapL; apply tL70_1; apply sL72_1
  apply tL72_0; apply tL19_1; apply tL71_0; apply tR26_1; apply tR26_0; apply sR25_1
  apply tR25_1; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- factor exit
theorem m23 (vR vX vY vA vH vN vQ vP vD : Nat) :
  R 77 (S true vD (P true (P false (S true vP (P true (P false (S true vQ (P true (P true (P false (S true vN (P true (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))))))))) (P true Z) ⟶*
  R 42 (P false (S true vR (P true Z))) (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (P true (S true vN (P false (P true (P true (S true vQ (P false (P true (S true vP (P false (P true (P true (S true vD Z)))))))))))))))))))))))))) := by
  apply tR77_1; apply sL77_1; apply tL77_1; apply tL77_0; apply sL76_1; apply tL76_1
  apply tL76_0; apply swapL; apply tL14_1; apply swapL; apply tL70_1; apply sL72_1
  apply tL72_0; apply swapL; apply tL19_1; apply swapL; apply tL71_1; apply sL73_1
  apply tL73_0; apply swapL; apply tL74_1; apply sL73_1; apply tL73_0; apply swapL
  apply tL74_1; apply sL73_1; apply tL73_0; apply swapL; apply tL74_1; apply sL73_1
  apply tL73_0; apply swapL; apply tL74_1; apply sL73_1; apply tL73_0; apply swapL
  apply tL74_1; apply sL73_1; apply blankL; apply tL73_0; apply blankL; apply tL74_0
  apply tR75_0; apply sR78_1; apply tR78_1; apply tR78_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- power unit
theorem m24 (vR vX vY vA vH vN vQ vP : Nat) :
  R 54 (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true Z))))))))))))))) ⟶*
  R 42 (P false (S true vR (P true Z))) (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true Z))))))))))))))))))))))) := by
  apply tR54_1; apply swapL; apply tL113_1; apply tR118_1; apply tR118_0; apply tL116_0
  apply tL73_1; apply sL73_1; apply tL73_0; apply swapL; apply tL74_1; apply sL73_1
  apply tL73_0; apply swapL; apply tL74_1; apply sL73_1; apply tL73_0; apply swapL
  apply tL74_1; apply sL73_1; apply blankL; apply tL73_0; apply blankL; apply tL74_0
  apply tR75_0; apply sR78_1; apply tR78_1; apply tR78_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- power done
theorem m25 (vR vX vY vH vN vQ vP : Nat) :
  R 54 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true Z))))))))))))))) ⟶*
  R 79 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (S true vH (P false (P true (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))) := by
  apply tR54_1; apply tL113_0; apply tR116_1; apply tR115_0; apply tR114_1; apply sR114_1
  apply tR114_0; apply swapL; apply tL96_1; apply swapL; apply tL115_1; apply tR117_1
  apply tR117_0; apply tR63_1; apply sR117_1; apply tR117_0; apply tR63_1; apply sR117_1
  apply tR117_0; apply tR63_1; apply sR117_1; apply tR117_0; apply tR63_1; apply blankR
  apply tR117_0; apply blankR; apply tR63_0; apply tL8_0; apply tL9_1; apply tL69_0
  apply sL104_1; apply tL104_1; apply tL104_0; apply sL103_1; apply tL103_1; apply tL103_0
  apply sL102_1; apply tL102_1; apply tL102_0; apply tL101_1; apply tL101_0; apply sL100_1
  apply tL100_1; apply tL100_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- mul done
theorem m26 (vR vY vA vH vN vQ vP vD : Nat) :
  R 42 (P false (S true vR (P true Z))) (P true (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true (S true vD Z)))))))))))))))))))))) ⟶*
  R 4 (S true vD (P false (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (P true (P false (S true vR (P true Z)))))))))))))))))))))))) (P true Z) := by
  apply tR42_1; apply tR110_0; apply tR111_1; apply sR111_1; apply tR111_0; apply tR112_1
  apply sR111_1; apply tR111_0; apply tR112_1; apply sR111_1; apply tR111_0; apply tR112_1
  apply sR111_1; apply tR111_0; apply tR112_1; apply sR111_1; apply tR111_0; apply tR112_1
  apply sR111_1; apply tR111_0; apply tR112_1; apply sR111_1; apply blankR; apply tR111_0
  apply blankR; apply tR112_0; apply tL3_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- mul x--
theorem m27 (vR vX vY vA vH vN vQ vP vD : Nat) :
  R 42 (P false (S true vR (P true Z))) (P true (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true (S true vD Z)))))))))))))))))))))))) ⟶*
  R 49 (S true vP (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))) (P true (P false (P true (S true vD Z)))) := by
  apply tR42_1; apply tR110_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply tR46_0; apply swapL; apply tL45_1
  apply tR45_0; apply tR47_1; apply sR46_1; apply blankR; apply tR46_0; apply swapL
  apply tL45_1; apply tR45_0; apply blankR; apply tR47_0; apply tL48_1; apply tL48_0
  apply sL50_1; apply tL50_1; apply tL50_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- prod done
theorem m28 (vR vX vY vA vH vN vQ vP : Nat) :
  R 4 (P false (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))))) (P true Z) ⟶*
  R 54 (S true vA (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true Z))))))))))))))) := by
  apply tR4_1; apply tL68_0; apply sL99_1; apply tL99_1; apply tL99_0; apply sL98_1
  apply tL98_1; apply tL98_0; apply sL97_1; apply tL97_1; apply tL97_0; apply sL53_1
  apply tL53_1; apply tL53_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- prod d--
theorem m29 (vR vX vY vA vH vN vQ vP vD : Nat) :
  R 4 (S true vD (P true (P false (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))))))) (P true Z) ⟶*
  R 133 (P false (S true vR (P true Z))) (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true (S true vD Z))))))))))))))))))))))) := by
  apply tR4_1; apply swapL; apply tL68_1; apply sL130_1; apply tL130_0; apply swapR
  apply tR129_1; apply tL129_0; apply swapL; apply tL131_1; apply sL130_1; apply tL130_0
  apply swapR; apply tR129_1; apply tL129_0; apply swapL; apply tL131_1; apply sL130_1
  apply tL130_0; apply swapR; apply tR129_1; apply tL129_0; apply swapL; apply tL131_1
  apply sL130_1; apply tL130_0; apply swapR; apply tR129_1; apply tL129_0; apply swapL
  apply tL131_1; apply sL130_1; apply tL130_0; apply swapR; apply tR129_1; apply tL129_0
  apply swapL; apply tL131_1; apply sL130_1; apply tL130_0; apply swapR; apply tR129_1
  apply tL129_0; apply swapL; apply tL131_1; apply sL130_1; apply tL130_0; apply swapR
  apply tR129_1; apply tL129_0; apply swapL; apply tL131_1; apply sL130_1; apply tL130_0
  apply swapR; apply tR129_1; apply tL129_0; apply swapL; apply tL131_1; apply sL130_1
  apply blankL; apply tL130_0; apply swapR; apply tR129_1; apply tL129_0; apply blankL
  apply tL131_0; apply tR132_1; apply tR132_0; apply sR134_1; apply tR134_1; apply tR134_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- prod x++
theorem m30 (vR vX vY vA vH vN vQ vP vD : Nat) :
  R 133 (P false (S true vR (P true Z))) (P true (S true vX (P false (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true (S true vD Z))))))))))))))))))))))) ⟶*
  R 4 (S true vD (P false (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P true (P false (S true vR (P true Z)))))))))))))))))))))))))) (P true Z) := by
  apply tR133_1; apply sR133_1; apply tR133_0; apply tR3_1; apply sR133_1; apply tR133_0
  apply tR3_1; apply sR133_1; apply tR133_0; apply tR3_1; apply sR133_1; apply tR133_0
  apply tR3_1; apply sR133_1; apply tR133_0; apply tR3_1; apply sR133_1; apply tR133_0
  apply tR3_1; apply sR133_1; apply tR133_0; apply tR3_1; apply sR133_1; apply blankR
  apply tR133_0; apply blankR; apply tR3_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- clear p
theorem m31 (vR vX vY vA vH vN vQ vP : Nat) :
  R 121 (S true vP (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))))))))))) (P true Z) ⟶*
  R 135 (P false (S true vX (P true (P false (S true vR (P true Z)))))) (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true Z)))))))))))))))) := by
  apply tR121_1; apply sL121_1; apply tL121_0; apply swapR; apply tR135_0; apply tL136_0
  apply sL137_1; apply tL137_1; apply tL137_0; apply swapL; apply tL39_1; apply sL137_1
  apply tL137_0; apply swapL; apply tL39_1; apply sL137_1; apply tL137_0; apply swapL
  apply tL39_1; apply sL137_1; apply tL137_0; apply swapL; apply tL39_1; apply sL137_1
  apply tL137_0; apply swapL; apply tL39_1; apply sL137_1; apply tL137_0; apply swapL
  apply tL39_1; apply sL137_1; apply blankL; apply tL137_0; apply blankL; apply tL39_0
  apply tR40_0; apply sR139_1; apply tR139_1; apply tR139_0; apply sR138_1; apply tR138_1
  apply tR138_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- repeat
theorem m32 (vR vX vA vH vN vQ vP : Nat) :
  R 135 (P false (S true vX (P true (P false (S true vR (P true Z)))))) (P true (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))) ⟶*
  R 0 (P false (S true vH (P true (P false (S true vA (P true (P false (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))))))) (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))) := by
  apply tR135_1; apply tR141_0; apply tR148_1; apply sR148_1; apply tR148_0; apply tR147_1
  apply sR147_1; apply tR147_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- compare
theorem m33 (vR vX vY vA vH vN vQ vP : Nat) :
  R 135 (P false (S true vX (P true (P false (S true vR (P true Z)))))) (P true (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))) ⟶*
  R 144 (P false (S true vX (P true (P false (S true vR (P true Z)))))) (P true (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))) := by
  apply tR135_1; apply tR141_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- copy first, S=1
theorem m34 (u : Tape) (vV : Nat) :
  R 49 (P false u) (P true (P false (P true (S true vV Z)))) ⟶*
  R 77 (S true vV (P true (P false (P true (P false u))))) (P true Z) := by
  apply tR49_1; apply tL86_0; apply tR90_0; apply tR90_0; apply tR90_1; apply tL55_1
  apply tR91_1; apply sR91_1; apply blankR; apply tR91_0; apply blankR; apply tR92_0
  apply blankR; apply tR93_0; apply tL75_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- copy first, S>1
theorem m35 (u : Tape) (vU vV : Nat) :
  R 49 (S true vU (P true (P false u))) (P true (P false (P true (S true vV Z)))) ⟶*
  R 49 (S true vU (P true (P false u))) (P false (P false (P true (S true vV (P true Z))))) := by
  apply tR49_1; apply swapL; apply tL86_1; apply tR87_0; apply tR87_0; apply tR87_1
  apply sR88_1; apply blankR; apply tR88_0; apply blankR; apply tR85_0; apply blankR
  apply tR89_0; apply tL48_0; apply tL50_1; apply sL50_1; apply tL50_1; apply tL50_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- copy more
theorem m36 (u : Tape) (vU vG vV : Nat) :
  R 49 (S false vG (P true (S true vU (P true (P false u))))) (P false (P false (P true (S true vV Z)))) ⟶*
  R 49 (S false vG (P false (S true vU (P true (P false u))))) (P false (P false (P true (S true vV (P true Z))))) := by
  apply tR49_0; apply sL49_0; apply tL49_1; apply swapL; apply tL86_1; apply tR87_0
  apply sR87_0; apply tR87_0; apply tR87_0; apply tR87_1; apply sR88_1; apply blankR
  apply tR88_0; apply blankR; apply tR85_0; apply blankR; apply tR89_0; apply tL48_0
  apply tL50_1; apply sL50_1; apply tL50_1; apply tL50_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- copy last
theorem m37 (u : Tape) (vG vV : Nat) :
  R 49 (S false vG (P true (P false u))) (P false (P false (P true (S true vV Z)))) ⟶*
  R 77 (S true vV (P true (P false (P true (S true vG (P true (P false u))))))) (P true Z) := by
  apply tR49_0; apply sL49_0; apply tL49_1; apply tL86_0; apply tR90_0; apply sR90_0
  apply tR90_0; apply tR90_0; apply tR90_1; apply tL55_1; apply tR91_1; apply sR91_1
  apply blankR; apply tR91_0; apply blankR; apply tR92_0; apply blankR; apply tR93_0
  apply tL75_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- seed divisor
theorem m38 (u : Tape) (vU : Nat) :
  R 23 (P false u) (P true (S true vU Z)) ⟶*
  R 50 (P false (S true vU (P true (P false u)))) (P true (P false (P true (P false (P true Z))))) := by
  apply tR23_1; apply sR23_1; apply blankR; apply tR23_0; apply blankR; apply tR22_0
  apply blankR; apply tR79_0; apply blankR; apply tR80_0; apply blankR; apply tR81_0
  apply blankR; apply tR82_0; apply tL83_0; apply tL84_1; apply tL84_1; apply tL84_1
  apply tL84_0; apply tR51_1; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- increment remainder
theorem m39 (u : Tape) (vU vG vV : Nat) :
  R 50 (S false vG (P false (S true vU (P true (P true (P false u)))))) (P true (P false (P true (S true vV (P false (P true (P false Z))))))) ⟶*
  R 50 (P true (S false vG (P false (P false (S true vU (P true (P false u))))))) (P true (P false (S true vV (P false (P true (P false Z)))))) := by
  apply tR50_1; apply swapL; apply tL50_0; apply sL49_0; apply swapL; apply tL49_1
  apply swapL; apply tL86_1; apply tR87_0; apply sR87_0; apply tR87_0; apply tR87_1
  apply tR88_0; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- increment remainder
theorem m40 (u : Tape) (vU vG vA vV : Nat) :
  R 50 (S true vA (P true (S false vG (P false (S true vU (P true (P true (P false u)))))))) (P true (P false (P true (S true vV (P false (P true (P false Z))))))) ⟶*
  R 50 (P true (S true vA (P true (S false vG (P false (P false (S true vU (P true (P false u))))))))) (P true (P false (S true vV (P false (P true (P false Z)))))) := by
  apply tR50_1; apply swapL; apply tL50_1; apply sL50_1; apply swapL; apply tL50_0
  apply sL49_0; apply swapL; apply tL49_1; apply swapL; apply tL86_1; apply tR87_0
  apply sR87_0; apply tR87_0; apply swapR; apply tR87_1; apply sR88_1; apply tR88_1
  apply tR88_0; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- wrap
theorem m41 (u : Tape) (vU vG vA : Nat) :
  R 50 (S true vA (P true (S false vG (P false (S true vU (P true (P true (P false u)))))))) (P true (P false (P false (P true (P false Z))))) ⟶*
  R 50 (S false vG (P false (P false (S true vU (P true (P false u)))))) (P true (P false (P true (S true vA (P false (P true (P true Z))))))) := by
  apply tR50_1; apply swapL; apply tL50_1; apply sL50_1; apply swapL; apply tL50_0
  apply sL49_0; apply swapL; apply tL49_1; apply swapL; apply tL86_1; apply tR87_0
  apply sR87_0; apply tR87_0; apply swapR; apply tR87_1; apply sR88_1; apply tR88_1
  apply tR88_0; apply tR85_0; apply tR89_1; apply tR20_0; apply tL21_1; apply tL83_0
  apply tL84_1; apply tL84_1; apply sL84_1; apply tL84_1; apply tL84_0; apply tR51_1
  apply swapR; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- divide exactly
theorem m42 (u : Tape) (vG vA : Nat) :
  R 50 (S true vA (P true (S false vG (P false (P true (P false u)))))) (P true (P false (P false (P true (P false Z))))) ⟶*
  R 68 (S true vG (P true (P false u))) (P false (P true Z)) := by
  apply tR50_1; apply sL50_1; apply tL50_1; apply swapL; apply tL50_0; apply sL49_0
  apply tL49_1; apply tL86_0; apply tR90_0; apply sR90_0; apply tR90_0; apply tR90_1
  apply tL55_1; apply tR91_1; apply sR91_1; apply tR91_1; apply tR91_0; apply tR92_0
  apply tR93_1; apply tR94_0; apply tL95_1; apply tL95_1; apply tL95_1; apply tL95_1
  apply sL95_1; apply tL95_1; apply tL95_0; apply tR96_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- increment remainder
theorem m43 (u : Tape) (vU vG vV : Nat) :
  R 50 (S false vG (P false (S true vU (P true (P true (P false u)))))) (P true (P false (P true (S true vV (P false (P true (P true Z))))))) ⟶*
  R 50 (P true (S false vG (P false (P false (S true vU (P true (P false u))))))) (P true (P false (S true vV (P false (P true (P true Z)))))) := by
  apply tR50_1; apply swapL; apply tL50_0; apply sL49_0; apply swapL; apply tL49_1
  apply swapL; apply tL86_1; apply tR87_0; apply sR87_0; apply tR87_0; apply tR87_1
  apply tR88_0; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- increment remainder
theorem m44 (u : Tape) (vU vG vA vV : Nat) :
  R 50 (S true vA (P true (S false vG (P false (S true vU (P true (P true (P false u)))))))) (P true (P false (P true (S true vV (P false (P true (P true Z))))))) ⟶*
  R 50 (P true (S true vA (P true (S false vG (P false (P false (S true vU (P true (P false u))))))))) (P true (P false (S true vV (P false (P true (P true Z)))))) := by
  apply tR50_1; apply swapL; apply tL50_1; apply sL50_1; apply swapL; apply tL50_0
  apply sL49_0; apply swapL; apply tL49_1; apply swapL; apply tL86_1; apply tR87_0
  apply sR87_0; apply tR87_0; apply swapR; apply tR87_1; apply sR88_1; apply tR88_1
  apply tR88_0; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- wrap
theorem m45 (u : Tape) (vU vG vA : Nat) :
  R 50 (S true vA (P true (S false vG (P false (S true vU (P true (P true (P false u)))))))) (P true (P false (P false (P true (P true Z))))) ⟶*
  R 50 (S false vG (P false (P false (S true vU (P true (P false u)))))) (P true (P false (P true (S true vA (P false (P true (P true Z))))))) := by
  apply tR50_1; apply swapL; apply tL50_1; apply sL50_1; apply swapL; apply tL50_0
  apply sL49_0; apply swapL; apply tL49_1; apply swapL; apply tL86_1; apply tR87_0
  apply sR87_0; apply tR87_0; apply swapR; apply tR87_1; apply sR88_1; apply tR88_1
  apply tR88_0; apply tR85_0; apply tR89_1; apply tR20_1; apply tL21_1; apply tL83_0
  apply tL84_1; apply tL84_1; apply sL84_1; apply tL84_1; apply tL84_0; apply tR51_1
  apply swapR; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- divide exactly
theorem m46 (u : Tape) (vG vA : Nat) :
  R 50 (S true vA (P true (S false vG (P false (P true (P false u)))))) (P true (P false (P false (P true (P true Z))))) ⟶*
  R 69 (S true vG (P true (P false u))) (P false Z) := by
  apply tR50_1; apply sL50_1; apply tL50_1; apply swapL; apply tL50_0; apply sL49_0
  apply tL49_1; apply tL86_0; apply tR90_0; apply sR90_0; apply tR90_0; apply tR90_1
  apply tL55_1; apply tR91_1; apply sR91_1; apply tR91_1; apply tR91_0; apply tR92_0
  apply tR93_1; apply tR94_1; apply tL69_1; apply tL69_1; apply tL69_1; apply tL69_1
  apply swapL; apply tL69_1; apply sL69_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- increase divisor
theorem m47 (u : Tape) (vG vV : Nat) :
  R 50 (S false vG (P false (P true (P false u)))) (P true (P false (P true (S true vV (P false (P true (P true Z))))))) ⟶*
  R 50 (P false (S true vG (P true (P false u)))) (P true (P false (P true (P true (S true vV (P false (P true (P false Z)))))))) := by
  apply tR50_1; apply swapL; apply tL50_0; apply sL49_0; apply tL49_1; apply tL86_0
  apply tR90_0; apply sR90_0; apply tR90_0; apply tR90_1; apply tL55_1; apply tR91_1
  apply tR91_0; apply tR92_1; apply sR80_1; apply tR80_0; apply tR81_1; apply tR82_1
  apply tL83_0; apply tL84_1; apply sL84_1; apply tL84_1; apply tL84_1; apply tL84_1
  apply tL84_0; apply tR51_1; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- increase divisor
theorem m48 (u : Tape) (vG vA vV : Nat) :
  R 50 (S true vA (P true (S false vG (P false (P true (P false u)))))) (P true (P false (P true (S true vV (P false (P true (P true Z))))))) ⟶*
  R 50 (P false (S true vG (P true (P false u)))) (P true (P false (P true (S true vA (P true (P true (S true vV (P false (P true (P false Z)))))))))) := by
  apply tR50_1; apply swapL; apply tL50_1; apply sL50_1; apply swapL; apply tL50_0
  apply sL49_0; apply tL49_1; apply tL86_0; apply tR90_0; apply sR90_0; apply tR90_0
  apply swapR; apply tR90_1; apply tL55_1; apply tR91_1; apply sR91_1; apply tR91_1
  apply tR91_0; apply tR92_1; apply sR80_1; apply tR80_0; apply tR81_1; apply tR82_1
  apply tL83_0; apply tL84_1; apply sL84_1; apply tL84_1; apply tL84_1; apply tL84_1
  apply sL84_1; apply tL84_1; apply tL84_0; apply tR51_1; apply swapR; apply tR85_1
  simp only [S, sp, sz, pz, lp, To.refl]

-- prime
theorem m49 (vR vX vY vA vH vN vQ vP : Nat) :
  R 68 (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))))) (P false (P true Z)) ⟶*
  R 54 (S true vA (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z)))))))))) (P true (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP (P false (P true Z))))))))))))))) := by
  apply tR68_0; apply sL99_1; apply tL99_1; apply tL99_0; apply sL98_1; apply tL98_1
  apply tL98_0; apply sL97_1; apply tL97_1; apply tL97_0; apply sL53_1; apply tL53_1
  apply tL53_0; apply swapL
  simp only [S, sp, sz, pz, lp, To.refl]

-- composite
theorem m50 (vR vX vY vA vH vN vQ vP : Nat) :
  R 69 (S true vP (P true (P false (S true vQ (P true (P false (S true vN (P true (P false (S true vH (P true (P false (S true vA (P true (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))))))))))))))))) (P false Z) ⟶*
  R 79 (P false (S true vY (P true (P false (S true vX (P true (P false (S true vR (P true Z))))))))) (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))) := by
  apply tR69_0; apply sL104_1; apply tL104_1; apply tL104_0; apply sL103_1; apply tL103_1
  apply tL103_0; apply sL102_1; apply tL102_1; apply tL102_0; apply sL101_1; apply tL101_1
  apply tL101_0; apply sL100_1; apply tL100_1; apply tL100_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- one cancellation
theorem m51 (vX vG vY vA vH vN vQ vP : Nat) :
  R 144 (S false vG (P false (P true (S true vX (P true (P false (P true Z))))))) (P true (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))) ⟶*
  R 144 (S false vG (P false (P false (P false (S true vX (P true (P false (P true Z)))))))) (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z))))))))))))))))) := by
  apply tR144_1; apply tR145_1; apply tL142_0; apply sL142_0; apply tL142_0; apply tL142_1
  apply swapL; apply tL143_1; apply tR144_0; apply tR144_0; apply sR144_0; apply tR144_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- right exhausted
theorem m52 (vX vG vA vH vN vQ vP : Nat) :
  R 144 (S false vG (P false (S true vX (P true (P false (P true Z)))))) (P true (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))) ⟶*
  R 149 (P false (P false (S false vG (P false (S true vX (P true (P false (P true Z)))))))) (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))) := by
  apply tR144_1; apply tR145_0
  simp only [S, sp, sz, pz, lp, To.refl]

-- left exhausted
theorem m53 (vG vY vA vH vN vQ vP : Nat) :
  R 144 (S false vG (P false (P true (P false (P true Z))))) (P true (P true (S true vY (P false (P true (S true vA (P false (P true (S true vH (P false (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))))))))))))) ⟶*
  R 22 (P false (S true vH (P true (P false (S true vA (P true (P false (P true (P false (P true (P true (P false (P true (P true (P true (P true (P true Z))))))))))))))))) (P true (S true vN (P false (P true (S true vQ (P false (P true (S true vP Z)))))))) := by
  apply tR144_1; apply tR145_1; apply tL142_0; apply sL142_0; apply tL142_0; apply tL142_1
  apply tL143_0; apply tL136_1; apply tR146_0; apply tR146_0; apply tR146_0; apply sR146_0
  apply tR146_0; apply tR146_1; apply sR10_1; apply tR10_0; apply swapL; apply tL11_0
  apply swapL; apply tL12_0
  cases vY with
  | zero =>
    apply swapL; apply tL13_0; apply swapL; apply tL14_0; apply swapL; apply tL15_0
    apply swapL; apply tL16_0
    cases vG with
    | zero =>
      apply blankL; apply tL17_0; apply blankL; apply tL18_0; apply blankL; apply tL19_0
      apply blankL; apply tL20_0; apply blankL; apply tL21_0; apply tR27_1; apply tR27_1
      apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
      apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
      apply tR23_1; apply sR23_1; apply tR23_0
      simp only [S, sp, sz, pz, lp, To.refl]
    | succ vG =>
      simp only [S]
      apply tL17_0
      cases vG with
      | zero =>
        apply blankL; apply tL18_0; apply blankL; apply tL19_0; apply blankL; apply tL20_0
        apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
        apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
        apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
        apply tR23_0
        simp only [S, sp, sz, pz, lp, To.refl]
      | succ vG =>
        simp only [S]
        apply tL18_0
        cases vG with
        | zero =>
          apply blankL; apply tL19_0; apply blankL; apply tL20_0; apply blankL; apply tL21_0
          apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0
          apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1
          apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
          simp only [S, sp, sz, pz, lp, To.refl]
        | succ vG =>
          simp only [S]
          apply tL19_0
          cases vG with
          | zero =>
            apply blankL; apply tL20_0; apply blankL; apply tL21_0; apply tR27_1; apply tR27_1
            apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
            apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
            apply tR23_1; apply sR23_1; apply tR23_0
            simp only [S, sp, sz, pz, lp, To.refl]
          | succ vG =>
            simp only [S]
            apply tL20_0
            cases vG with
            | zero =>
              apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vG =>
              simp only [S]
              apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
              apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
  | succ vY =>
    simp only [S]
    apply tL13_0
    cases vY with
    | zero =>
      apply swapL; apply tL14_0; apply swapL; apply tL15_0; apply swapL; apply tL16_0
      apply swapL; apply tL17_0
      cases vG with
      | zero =>
        apply blankL; apply tL18_0; apply blankL; apply tL19_0; apply blankL; apply tL20_0
        apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
        apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
        apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
        apply tR23_0
        simp only [S, sp, sz, pz, lp, To.refl]
      | succ vG =>
        simp only [S]
        apply tL18_0
        cases vG with
        | zero =>
          apply blankL; apply tL19_0; apply blankL; apply tL20_0; apply blankL; apply tL21_0
          apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0
          apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1
          apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
          simp only [S, sp, sz, pz, lp, To.refl]
        | succ vG =>
          simp only [S]
          apply tL19_0
          cases vG with
          | zero =>
            apply blankL; apply tL20_0; apply blankL; apply tL21_0; apply tR27_1; apply tR27_1
            apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
            apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
            apply tR23_1; apply sR23_1; apply tR23_0
            simp only [S, sp, sz, pz, lp, To.refl]
          | succ vG =>
            simp only [S]
            apply tL20_0
            cases vG with
            | zero =>
              apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vG =>
              simp only [S]
              apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
              apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
    | succ vY =>
      simp only [S]
      apply tL14_0
      cases vY with
      | zero =>
        apply swapL; apply tL15_0; apply swapL; apply tL16_0; apply swapL; apply tL17_0
        apply swapL; apply tL18_0
        cases vG with
        | zero =>
          apply blankL; apply tL19_0; apply blankL; apply tL20_0; apply blankL; apply tL21_0
          apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0
          apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1
          apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
          simp only [S, sp, sz, pz, lp, To.refl]
        | succ vG =>
          simp only [S]
          apply tL19_0
          cases vG with
          | zero =>
            apply blankL; apply tL20_0; apply blankL; apply tL21_0; apply tR27_1; apply tR27_1
            apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
            apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
            apply tR23_1; apply sR23_1; apply tR23_0
            simp only [S, sp, sz, pz, lp, To.refl]
          | succ vG =>
            simp only [S]
            apply tL20_0
            cases vG with
            | zero =>
              apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vG =>
              simp only [S]
              apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
              apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
      | succ vY =>
        simp only [S]
        apply tL15_0
        cases vY with
        | zero =>
          apply swapL; apply tL16_0; apply swapL; apply tL17_0; apply swapL; apply tL18_0
          apply swapL; apply tL19_0
          cases vG with
          | zero =>
            apply blankL; apply tL20_0; apply blankL; apply tL21_0; apply tR27_1; apply tR27_1
            apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
            apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
            apply tR23_1; apply sR23_1; apply tR23_0
            simp only [S, sp, sz, pz, lp, To.refl]
          | succ vG =>
            simp only [S]
            apply tL20_0
            cases vG with
            | zero =>
              apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vG =>
              simp only [S]
              apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
              apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
        | succ vY =>
          simp only [S]
          apply tL16_0
          cases vY with
          | zero =>
            apply swapL; apply tL17_0; apply swapL; apply tL18_0; apply swapL; apply tL19_0
            apply swapL; apply tL20_0
            cases vG with
            | zero =>
              apply blankL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vG =>
              simp only [S]
              apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
              apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
          | succ vY =>
            simp only [S]
            apply tL17_0
            cases vY with
            | zero =>
              apply swapL; apply tL18_0; apply swapL; apply tL19_0; apply swapL; apply tL20_0
              apply swapL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
              apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
              apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
              apply tR23_0
              simp only [S, sp, sz, pz, lp, To.refl]
            | succ vY =>
              simp only [S]
              apply tL18_0
              cases vY with
              | zero =>
                apply swapL; apply tL19_0; apply swapL; apply tL20_0; apply swapL; apply tL21_0
                apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0
                apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1
                apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
                simp only [S, sp, sz, pz, lp, To.refl]
              | succ vY =>
                simp only [S]
                apply tL19_0
                cases vY with
                | zero =>
                  apply swapL; apply tL20_0; apply swapL; apply tL21_0; apply tR27_1; apply tR27_1
                  apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1
                  apply tR26_0; apply tR25_1; apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0
                  apply tR23_1; apply sR23_1; apply tR23_0
                  simp only [S, sp, sz, pz, lp, To.refl]
                | succ vY =>
                  simp only [S]
                  apply tL20_0
                  cases vY with
                  | zero =>
                    apply swapL; apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
                    apply tR27_1; apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1
                    apply tR25_0; apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1
                    apply tR23_0
                    simp only [S, sp, sz, pz, lp, To.refl]
                  | succ vY =>
                    simp only [S]
                    apply tL21_0; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1; apply tR27_1
                    apply tR27_0; apply tR26_1; apply tR26_1; apply tR26_0; apply tR25_1; apply tR25_0
                    apply tR24_1; apply sR24_1; apply tR24_0; apply tR23_1; apply sR23_1; apply tR23_0
                    simp only [S, sp, sz, pz, lp, To.refl]

end M149
