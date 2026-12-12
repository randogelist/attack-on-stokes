import KTheta6N.Spine.KTMiddle01
import KTheta6N.Spine.KTMiddle02
import KTheta6N.Spine.KTMiddle03
import KTheta6N.Spine.KTMiddle04
import KTheta6N.Spine.KTMiddle05
import KTheta6N.Spine.KTMiddle06
import KTheta6N.Spine.KTMiddle07
import KTheta6N.Spine.KTMiddle08

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleJoinStart : middleBandLow 0 = (0 : Int) := rfl

private theorem middleJoin01 : middleBandLow 14 = (-4782717 : Int) := by
  calc
    middleBandLow 14 = middleBandLow 0 + middleSlice 0 14 :=
      middleBandLow_split 0 14
    _ = _ := by rw [middleJoinStart, middleChunk01Exact] <;> decide

private theorem middleJoin02 : middleBandLow 28 = (-4799850 : Int) := by
  calc
    middleBandLow 28 = middleBandLow 14 + middleSlice 14 14 :=
      middleBandLow_split 14 14
    _ = _ := by rw [middleJoin01, middleChunk02Exact] <;> decide

private theorem middleJoin03 : middleBandLow 42 = (-4803497 : Int) := by
  calc
    middleBandLow 42 = middleBandLow 28 + middleSlice 28 14 :=
      middleBandLow_split 28 14
    _ = _ := by rw [middleJoin02, middleChunk03Exact] <;> decide

private theorem middleJoin04 : middleBandLow 55 = (-4804920 : Int) := by
  calc
    middleBandLow 55 = middleBandLow 42 + middleSlice 42 13 :=
      middleBandLow_split 42 13
    _ = _ := by rw [middleJoin03, middleChunk04Exact] <;> decide

private theorem middleJoin05 : middleBandLow 68 = (-4805755 : Int) := by
  calc
    middleBandLow 68 = middleBandLow 55 + middleSlice 55 13 :=
      middleBandLow_split 55 13
    _ = _ := by rw [middleJoin04, middleChunk05Exact] <;> decide

private theorem middleJoin06 : middleBandLow 81 = (-4806344 : Int) := by
  calc
    middleBandLow 81 = middleBandLow 68 + middleSlice 68 13 :=
      middleBandLow_split 68 13
    _ = _ := by rw [middleJoin05, middleChunk06Exact] <;> decide

private theorem middleJoin07 : middleBandLow 94 = (-4806822 : Int) := by
  calc
    middleBandLow 94 = middleBandLow 81 + middleSlice 81 13 :=
      middleBandLow_split 81 13
    _ = _ := by rw [middleJoin06, middleChunk07Exact] <;> decide

private theorem middleJoin08 : middleBandLow 107 = (-4807230 : Int) := by
  calc
    middleBandLow 107 = middleBandLow 94 + middleSlice 94 13 :=
      middleBandLow_split 94 13
    _ = _ := by rw [middleJoin07, middleChunk08Exact] <;> decide

theorem middleBandLow_exact : middleBandLow 107 = (-4807230 : Int) :=
  middleJoin08

theorem middleBandOneTwo_exact : middleBandOneTwo = (11117417 : Int) := by decide +kernel

theorem middleBandTwoThree_exact : middleBandTwoThree = (-8038607 : Int) := by decide +kernel

theorem middleFreezeCertificate :
    middleCounts = (4494,21,7) ∧
    middleBandLow 107 = (-4807230 : Int) ∧
    middleBandOneTwo = (11117417 : Int) ∧
    middleBandTwoThree = (-8038607 : Int) :=
  ⟨middleCounts_exact, middleBandLow_exact, middleBandOneTwo_exact,
    middleBandTwoThree_exact⟩

theorem middleFrozenLowerTotal :
    middleBandLow 107 + middleBandOneTwo + middleBandTwoThree =
      (-1728420 : Int) := by
  rw [middleBandLow_exact, middleBandOneTwo_exact, middleBandTwoThree_exact] <;> decide

theorem middleTotalAt_frozen : middleTotalAt 1 = (-1728420 : Int) :=
  middleFrozenLowerTotal

end KTheta
