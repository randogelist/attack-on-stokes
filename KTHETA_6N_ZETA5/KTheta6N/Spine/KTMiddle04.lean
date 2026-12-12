import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB043 : middleFullBlock 43 = (-150 : Int) := by decide +kernel
private theorem middleB044 : middleFullBlock 44 = (-139 : Int) := by decide +kernel
private theorem middleB045 : middleFullBlock 45 = (-133 : Int) := by decide +kernel
private theorem middleB046 : middleFullBlock 46 = (-123 : Int) := by decide +kernel
private theorem middleB047 : middleFullBlock 47 = (-120 : Int) := by decide +kernel
private theorem middleB048 : middleFullBlock 48 = (-109 : Int) := by decide +kernel
private theorem middleB049 : middleFullBlock 49 = (-107 : Int) := by decide +kernel
private theorem middleB050 : middleFullBlock 50 = (-102 : Int) := by decide +kernel
private theorem middleB051 : middleFullBlock 51 = (-95 : Int) := by decide +kernel
private theorem middleB052 : middleFullBlock 52 = (-91 : Int) := by decide +kernel
private theorem middleB053 : middleFullBlock 53 = (-90 : Int) := by decide +kernel
private theorem middleB054 : middleFullBlock 54 = (-85 : Int) := by decide +kernel
private theorem middleB055 : middleFullBlock 55 = (-79 : Int) := by decide +kernel

private theorem middleChunk04Start : middleSlice 42 0 = (0 : Int) := rfl

private theorem middleChunk04After1 : middleSlice 42 1 = (-150 : Int) := by
  change middleSlice 42 0 + middleFullBlock 43 = _
  rw [middleChunk04Start, middleB043] <;> decide

private theorem middleChunk04After2 : middleSlice 42 2 = (-289 : Int) := by
  change middleSlice 42 1 + middleFullBlock 44 = _
  rw [middleChunk04After1, middleB044] <;> decide

private theorem middleChunk04After3 : middleSlice 42 3 = (-422 : Int) := by
  change middleSlice 42 2 + middleFullBlock 45 = _
  rw [middleChunk04After2, middleB045] <;> decide

private theorem middleChunk04After4 : middleSlice 42 4 = (-545 : Int) := by
  change middleSlice 42 3 + middleFullBlock 46 = _
  rw [middleChunk04After3, middleB046] <;> decide

private theorem middleChunk04After5 : middleSlice 42 5 = (-665 : Int) := by
  change middleSlice 42 4 + middleFullBlock 47 = _
  rw [middleChunk04After4, middleB047] <;> decide

private theorem middleChunk04After6 : middleSlice 42 6 = (-774 : Int) := by
  change middleSlice 42 5 + middleFullBlock 48 = _
  rw [middleChunk04After5, middleB048] <;> decide

private theorem middleChunk04After7 : middleSlice 42 7 = (-881 : Int) := by
  change middleSlice 42 6 + middleFullBlock 49 = _
  rw [middleChunk04After6, middleB049] <;> decide

private theorem middleChunk04After8 : middleSlice 42 8 = (-983 : Int) := by
  change middleSlice 42 7 + middleFullBlock 50 = _
  rw [middleChunk04After7, middleB050] <;> decide

private theorem middleChunk04After9 : middleSlice 42 9 = (-1078 : Int) := by
  change middleSlice 42 8 + middleFullBlock 51 = _
  rw [middleChunk04After8, middleB051] <;> decide

private theorem middleChunk04After10 : middleSlice 42 10 = (-1169 : Int) := by
  change middleSlice 42 9 + middleFullBlock 52 = _
  rw [middleChunk04After9, middleB052] <;> decide

private theorem middleChunk04After11 : middleSlice 42 11 = (-1259 : Int) := by
  change middleSlice 42 10 + middleFullBlock 53 = _
  rw [middleChunk04After10, middleB053] <;> decide

private theorem middleChunk04After12 : middleSlice 42 12 = (-1344 : Int) := by
  change middleSlice 42 11 + middleFullBlock 54 = _
  rw [middleChunk04After11, middleB054] <;> decide

theorem middleChunk04Exact : middleSlice 42 13 = (-1423 : Int) := by
  change middleSlice 42 12 + middleFullBlock 55 = _
  rw [middleChunk04After12, middleB055] <;> decide

end KTheta
