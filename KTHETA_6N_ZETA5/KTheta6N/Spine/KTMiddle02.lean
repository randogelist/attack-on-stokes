import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB015 : middleFullBlock 15 = (-2803 : Int) := by decide +kernel
private theorem middleB016 : middleFullBlock 16 = (-2328 : Int) := by decide +kernel
private theorem middleB017 : middleFullBlock 17 = (-1956 : Int) := by decide +kernel
private theorem middleB018 : middleFullBlock 18 = (-1656 : Int) := by decide +kernel
private theorem middleB019 : middleFullBlock 19 = (-1418 : Int) := by decide +kernel
private theorem middleB020 : middleFullBlock 20 = (-1225 : Int) := by decide +kernel
private theorem middleB021 : middleFullBlock 21 = (-1065 : Int) := by decide +kernel
private theorem middleB022 : middleFullBlock 22 = (-936 : Int) := by decide +kernel
private theorem middleB023 : middleFullBlock 23 = (-819 : Int) := by decide +kernel
private theorem middleB024 : middleFullBlock 24 = (-722 : Int) := by decide +kernel
private theorem middleB025 : middleFullBlock 25 = (-644 : Int) := by decide +kernel
private theorem middleB026 : middleFullBlock 26 = (-577 : Int) := by decide +kernel
private theorem middleB027 : middleFullBlock 27 = (-517 : Int) := by decide +kernel
private theorem middleB028 : middleFullBlock 28 = (-467 : Int) := by decide +kernel

private theorem middleChunk02Start : middleSlice 14 0 = (0 : Int) := rfl

private theorem middleChunk02After1 : middleSlice 14 1 = (-2803 : Int) := by
  change middleSlice 14 0 + middleFullBlock 15 = _
  rw [middleChunk02Start, middleB015] <;> decide

private theorem middleChunk02After2 : middleSlice 14 2 = (-5131 : Int) := by
  change middleSlice 14 1 + middleFullBlock 16 = _
  rw [middleChunk02After1, middleB016] <;> decide

private theorem middleChunk02After3 : middleSlice 14 3 = (-7087 : Int) := by
  change middleSlice 14 2 + middleFullBlock 17 = _
  rw [middleChunk02After2, middleB017] <;> decide

private theorem middleChunk02After4 : middleSlice 14 4 = (-8743 : Int) := by
  change middleSlice 14 3 + middleFullBlock 18 = _
  rw [middleChunk02After3, middleB018] <;> decide

private theorem middleChunk02After5 : middleSlice 14 5 = (-10161 : Int) := by
  change middleSlice 14 4 + middleFullBlock 19 = _
  rw [middleChunk02After4, middleB019] <;> decide

private theorem middleChunk02After6 : middleSlice 14 6 = (-11386 : Int) := by
  change middleSlice 14 5 + middleFullBlock 20 = _
  rw [middleChunk02After5, middleB020] <;> decide

private theorem middleChunk02After7 : middleSlice 14 7 = (-12451 : Int) := by
  change middleSlice 14 6 + middleFullBlock 21 = _
  rw [middleChunk02After6, middleB021] <;> decide

private theorem middleChunk02After8 : middleSlice 14 8 = (-13387 : Int) := by
  change middleSlice 14 7 + middleFullBlock 22 = _
  rw [middleChunk02After7, middleB022] <;> decide

private theorem middleChunk02After9 : middleSlice 14 9 = (-14206 : Int) := by
  change middleSlice 14 8 + middleFullBlock 23 = _
  rw [middleChunk02After8, middleB023] <;> decide

private theorem middleChunk02After10 : middleSlice 14 10 = (-14928 : Int) := by
  change middleSlice 14 9 + middleFullBlock 24 = _
  rw [middleChunk02After9, middleB024] <;> decide

private theorem middleChunk02After11 : middleSlice 14 11 = (-15572 : Int) := by
  change middleSlice 14 10 + middleFullBlock 25 = _
  rw [middleChunk02After10, middleB025] <;> decide

private theorem middleChunk02After12 : middleSlice 14 12 = (-16149 : Int) := by
  change middleSlice 14 11 + middleFullBlock 26 = _
  rw [middleChunk02After11, middleB026] <;> decide

private theorem middleChunk02After13 : middleSlice 14 13 = (-16666 : Int) := by
  change middleSlice 14 12 + middleFullBlock 27 = _
  rw [middleChunk02After12, middleB027] <;> decide

theorem middleChunk02Exact : middleSlice 14 14 = (-17133 : Int) := by
  change middleSlice 14 13 + middleFullBlock 28 = _
  rw [middleChunk02After13, middleB028] <;> decide

end KTheta
