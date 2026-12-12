import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB029 : middleFullBlock 29 = (-427 : Int) := by decide +kernel
private theorem middleB030 : middleFullBlock 30 = (-382 : Int) := by decide +kernel
private theorem middleB031 : middleFullBlock 31 = (-352 : Int) := by decide +kernel
private theorem middleB032 : middleFullBlock 32 = (-322 : Int) := by decide +kernel
private theorem middleB033 : middleFullBlock 33 = (-297 : Int) := by decide +kernel
private theorem middleB034 : middleFullBlock 34 = (-275 : Int) := by decide +kernel
private theorem middleB035 : middleFullBlock 35 = (-251 : Int) := by decide +kernel
private theorem middleB036 : middleFullBlock 36 = (-237 : Int) := by decide +kernel
private theorem middleB037 : middleFullBlock 37 = (-217 : Int) := by decide +kernel
private theorem middleB038 : middleFullBlock 38 = (-199 : Int) := by decide +kernel
private theorem middleB039 : middleFullBlock 39 = (-189 : Int) := by decide +kernel
private theorem middleB040 : middleFullBlock 40 = (-176 : Int) := by decide +kernel
private theorem middleB041 : middleFullBlock 41 = (-166 : Int) := by decide +kernel
private theorem middleB042 : middleFullBlock 42 = (-157 : Int) := by decide +kernel

private theorem middleChunk03Start : middleSlice 28 0 = (0 : Int) := rfl

private theorem middleChunk03After1 : middleSlice 28 1 = (-427 : Int) := by
  change middleSlice 28 0 + middleFullBlock 29 = _
  rw [middleChunk03Start, middleB029] <;> decide

private theorem middleChunk03After2 : middleSlice 28 2 = (-809 : Int) := by
  change middleSlice 28 1 + middleFullBlock 30 = _
  rw [middleChunk03After1, middleB030] <;> decide

private theorem middleChunk03After3 : middleSlice 28 3 = (-1161 : Int) := by
  change middleSlice 28 2 + middleFullBlock 31 = _
  rw [middleChunk03After2, middleB031] <;> decide

private theorem middleChunk03After4 : middleSlice 28 4 = (-1483 : Int) := by
  change middleSlice 28 3 + middleFullBlock 32 = _
  rw [middleChunk03After3, middleB032] <;> decide

private theorem middleChunk03After5 : middleSlice 28 5 = (-1780 : Int) := by
  change middleSlice 28 4 + middleFullBlock 33 = _
  rw [middleChunk03After4, middleB033] <;> decide

private theorem middleChunk03After6 : middleSlice 28 6 = (-2055 : Int) := by
  change middleSlice 28 5 + middleFullBlock 34 = _
  rw [middleChunk03After5, middleB034] <;> decide

private theorem middleChunk03After7 : middleSlice 28 7 = (-2306 : Int) := by
  change middleSlice 28 6 + middleFullBlock 35 = _
  rw [middleChunk03After6, middleB035] <;> decide

private theorem middleChunk03After8 : middleSlice 28 8 = (-2543 : Int) := by
  change middleSlice 28 7 + middleFullBlock 36 = _
  rw [middleChunk03After7, middleB036] <;> decide

private theorem middleChunk03After9 : middleSlice 28 9 = (-2760 : Int) := by
  change middleSlice 28 8 + middleFullBlock 37 = _
  rw [middleChunk03After8, middleB037] <;> decide

private theorem middleChunk03After10 : middleSlice 28 10 = (-2959 : Int) := by
  change middleSlice 28 9 + middleFullBlock 38 = _
  rw [middleChunk03After9, middleB038] <;> decide

private theorem middleChunk03After11 : middleSlice 28 11 = (-3148 : Int) := by
  change middleSlice 28 10 + middleFullBlock 39 = _
  rw [middleChunk03After10, middleB039] <;> decide

private theorem middleChunk03After12 : middleSlice 28 12 = (-3324 : Int) := by
  change middleSlice 28 11 + middleFullBlock 40 = _
  rw [middleChunk03After11, middleB040] <;> decide

private theorem middleChunk03After13 : middleSlice 28 13 = (-3490 : Int) := by
  change middleSlice 28 12 + middleFullBlock 41 = _
  rw [middleChunk03After12, middleB041] <;> decide

theorem middleChunk03Exact : middleSlice 28 14 = (-3647 : Int) := by
  change middleSlice 28 13 + middleFullBlock 42 = _
  rw [middleChunk03After13, middleB042] <;> decide

end KTheta
