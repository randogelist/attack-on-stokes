import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB095 : middleFullBlock 95 = (-33 : Int) := by decide +kernel
private theorem middleB096 : middleFullBlock 96 = (-34 : Int) := by decide +kernel
private theorem middleB097 : middleFullBlock 97 = (-34 : Int) := by decide +kernel
private theorem middleB098 : middleFullBlock 98 = (-31 : Int) := by decide +kernel
private theorem middleB099 : middleFullBlock 99 = (-30 : Int) := by decide +kernel
private theorem middleB100 : middleFullBlock 100 = (-32 : Int) := by decide +kernel
private theorem middleB101 : middleFullBlock 101 = (-32 : Int) := by decide +kernel
private theorem middleB102 : middleFullBlock 102 = (-31 : Int) := by decide +kernel
private theorem middleB103 : middleFullBlock 103 = (-31 : Int) := by decide +kernel
private theorem middleB104 : middleFullBlock 104 = (-28 : Int) := by decide +kernel
private theorem middleB105 : middleFullBlock 105 = (-29 : Int) := by decide +kernel
private theorem middleB106 : middleFullBlock 106 = (-29 : Int) := by decide +kernel
private theorem middleB107 : middleFullBlock 107 = (-34 : Int) := by decide +kernel

private theorem middleChunk08Start : middleSlice 94 0 = (0 : Int) := rfl

private theorem middleChunk08After1 : middleSlice 94 1 = (-33 : Int) := by
  change middleSlice 94 0 + middleFullBlock 95 = _
  rw [middleChunk08Start, middleB095] <;> decide

private theorem middleChunk08After2 : middleSlice 94 2 = (-67 : Int) := by
  change middleSlice 94 1 + middleFullBlock 96 = _
  rw [middleChunk08After1, middleB096] <;> decide

private theorem middleChunk08After3 : middleSlice 94 3 = (-101 : Int) := by
  change middleSlice 94 2 + middleFullBlock 97 = _
  rw [middleChunk08After2, middleB097] <;> decide

private theorem middleChunk08After4 : middleSlice 94 4 = (-132 : Int) := by
  change middleSlice 94 3 + middleFullBlock 98 = _
  rw [middleChunk08After3, middleB098] <;> decide

private theorem middleChunk08After5 : middleSlice 94 5 = (-162 : Int) := by
  change middleSlice 94 4 + middleFullBlock 99 = _
  rw [middleChunk08After4, middleB099] <;> decide

private theorem middleChunk08After6 : middleSlice 94 6 = (-194 : Int) := by
  change middleSlice 94 5 + middleFullBlock 100 = _
  rw [middleChunk08After5, middleB100] <;> decide

private theorem middleChunk08After7 : middleSlice 94 7 = (-226 : Int) := by
  change middleSlice 94 6 + middleFullBlock 101 = _
  rw [middleChunk08After6, middleB101] <;> decide

private theorem middleChunk08After8 : middleSlice 94 8 = (-257 : Int) := by
  change middleSlice 94 7 + middleFullBlock 102 = _
  rw [middleChunk08After7, middleB102] <;> decide

private theorem middleChunk08After9 : middleSlice 94 9 = (-288 : Int) := by
  change middleSlice 94 8 + middleFullBlock 103 = _
  rw [middleChunk08After8, middleB103] <;> decide

private theorem middleChunk08After10 : middleSlice 94 10 = (-316 : Int) := by
  change middleSlice 94 9 + middleFullBlock 104 = _
  rw [middleChunk08After9, middleB104] <;> decide

private theorem middleChunk08After11 : middleSlice 94 11 = (-345 : Int) := by
  change middleSlice 94 10 + middleFullBlock 105 = _
  rw [middleChunk08After10, middleB105] <;> decide

private theorem middleChunk08After12 : middleSlice 94 12 = (-374 : Int) := by
  change middleSlice 94 11 + middleFullBlock 106 = _
  rw [middleChunk08After11, middleB106] <;> decide

theorem middleChunk08Exact : middleSlice 94 13 = (-408 : Int) := by
  change middleSlice 94 12 + middleFullBlock 107 = _
  rw [middleChunk08After12, middleB107] <;> decide

end KTheta
