import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB082 : middleFullBlock 82 = (-39 : Int) := by decide +kernel
private theorem middleB083 : middleFullBlock 83 = (-41 : Int) := by decide +kernel
private theorem middleB084 : middleFullBlock 84 = (-38 : Int) := by decide +kernel
private theorem middleB085 : middleFullBlock 85 = (-40 : Int) := by decide +kernel
private theorem middleB086 : middleFullBlock 86 = (-36 : Int) := by decide +kernel
private theorem middleB087 : middleFullBlock 87 = (-36 : Int) := by decide +kernel
private theorem middleB088 : middleFullBlock 88 = (-37 : Int) := by decide +kernel
private theorem middleB089 : middleFullBlock 89 = (-37 : Int) := by decide +kernel
private theorem middleB090 : middleFullBlock 90 = (-34 : Int) := by decide +kernel
private theorem middleB091 : middleFullBlock 91 = (-34 : Int) := by decide +kernel
private theorem middleB092 : middleFullBlock 92 = (-36 : Int) := by decide +kernel
private theorem middleB093 : middleFullBlock 93 = (-35 : Int) := by decide +kernel
private theorem middleB094 : middleFullBlock 94 = (-35 : Int) := by decide +kernel

private theorem middleChunk07Start : middleSlice 81 0 = (0 : Int) := rfl

private theorem middleChunk07After1 : middleSlice 81 1 = (-39 : Int) := by
  change middleSlice 81 0 + middleFullBlock 82 = _
  rw [middleChunk07Start, middleB082] <;> decide

private theorem middleChunk07After2 : middleSlice 81 2 = (-80 : Int) := by
  change middleSlice 81 1 + middleFullBlock 83 = _
  rw [middleChunk07After1, middleB083] <;> decide

private theorem middleChunk07After3 : middleSlice 81 3 = (-118 : Int) := by
  change middleSlice 81 2 + middleFullBlock 84 = _
  rw [middleChunk07After2, middleB084] <;> decide

private theorem middleChunk07After4 : middleSlice 81 4 = (-158 : Int) := by
  change middleSlice 81 3 + middleFullBlock 85 = _
  rw [middleChunk07After3, middleB085] <;> decide

private theorem middleChunk07After5 : middleSlice 81 5 = (-194 : Int) := by
  change middleSlice 81 4 + middleFullBlock 86 = _
  rw [middleChunk07After4, middleB086] <;> decide

private theorem middleChunk07After6 : middleSlice 81 6 = (-230 : Int) := by
  change middleSlice 81 5 + middleFullBlock 87 = _
  rw [middleChunk07After5, middleB087] <;> decide

private theorem middleChunk07After7 : middleSlice 81 7 = (-267 : Int) := by
  change middleSlice 81 6 + middleFullBlock 88 = _
  rw [middleChunk07After6, middleB088] <;> decide

private theorem middleChunk07After8 : middleSlice 81 8 = (-304 : Int) := by
  change middleSlice 81 7 + middleFullBlock 89 = _
  rw [middleChunk07After7, middleB089] <;> decide

private theorem middleChunk07After9 : middleSlice 81 9 = (-338 : Int) := by
  change middleSlice 81 8 + middleFullBlock 90 = _
  rw [middleChunk07After8, middleB090] <;> decide

private theorem middleChunk07After10 : middleSlice 81 10 = (-372 : Int) := by
  change middleSlice 81 9 + middleFullBlock 91 = _
  rw [middleChunk07After9, middleB091] <;> decide

private theorem middleChunk07After11 : middleSlice 81 11 = (-408 : Int) := by
  change middleSlice 81 10 + middleFullBlock 92 = _
  rw [middleChunk07After10, middleB092] <;> decide

private theorem middleChunk07After12 : middleSlice 81 12 = (-443 : Int) := by
  change middleSlice 81 11 + middleFullBlock 93 = _
  rw [middleChunk07After11, middleB093] <;> decide

theorem middleChunk07Exact : middleSlice 81 13 = (-478 : Int) := by
  change middleSlice 81 12 + middleFullBlock 94 = _
  rw [middleChunk07After12, middleB094] <;> decide

end KTheta
