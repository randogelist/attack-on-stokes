import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB056 : middleFullBlock 56 = (-82 : Int) := by decide +kernel
private theorem middleB057 : middleFullBlock 57 = (-75 : Int) := by decide +kernel
private theorem middleB058 : middleFullBlock 58 = (-70 : Int) := by decide +kernel
private theorem middleB059 : middleFullBlock 59 = (-71 : Int) := by decide +kernel
private theorem middleB060 : middleFullBlock 60 = (-70 : Int) := by decide +kernel
private theorem middleB061 : middleFullBlock 61 = (-61 : Int) := by decide +kernel
private theorem middleB062 : middleFullBlock 62 = (-67 : Int) := by decide +kernel
private theorem middleB063 : middleFullBlock 63 = (-63 : Int) := by decide +kernel
private theorem middleB064 : middleFullBlock 64 = (-59 : Int) := by decide +kernel
private theorem middleB065 : middleFullBlock 65 = (-55 : Int) := by decide +kernel
private theorem middleB066 : middleFullBlock 66 = (-55 : Int) := by decide +kernel
private theorem middleB067 : middleFullBlock 67 = (-56 : Int) := by decide +kernel
private theorem middleB068 : middleFullBlock 68 = (-51 : Int) := by decide +kernel

private theorem middleChunk05Start : middleSlice 55 0 = (0 : Int) := rfl

private theorem middleChunk05After1 : middleSlice 55 1 = (-82 : Int) := by
  change middleSlice 55 0 + middleFullBlock 56 = _
  rw [middleChunk05Start, middleB056] <;> decide

private theorem middleChunk05After2 : middleSlice 55 2 = (-157 : Int) := by
  change middleSlice 55 1 + middleFullBlock 57 = _
  rw [middleChunk05After1, middleB057] <;> decide

private theorem middleChunk05After3 : middleSlice 55 3 = (-227 : Int) := by
  change middleSlice 55 2 + middleFullBlock 58 = _
  rw [middleChunk05After2, middleB058] <;> decide

private theorem middleChunk05After4 : middleSlice 55 4 = (-298 : Int) := by
  change middleSlice 55 3 + middleFullBlock 59 = _
  rw [middleChunk05After3, middleB059] <;> decide

private theorem middleChunk05After5 : middleSlice 55 5 = (-368 : Int) := by
  change middleSlice 55 4 + middleFullBlock 60 = _
  rw [middleChunk05After4, middleB060] <;> decide

private theorem middleChunk05After6 : middleSlice 55 6 = (-429 : Int) := by
  change middleSlice 55 5 + middleFullBlock 61 = _
  rw [middleChunk05After5, middleB061] <;> decide

private theorem middleChunk05After7 : middleSlice 55 7 = (-496 : Int) := by
  change middleSlice 55 6 + middleFullBlock 62 = _
  rw [middleChunk05After6, middleB062] <;> decide

private theorem middleChunk05After8 : middleSlice 55 8 = (-559 : Int) := by
  change middleSlice 55 7 + middleFullBlock 63 = _
  rw [middleChunk05After7, middleB063] <;> decide

private theorem middleChunk05After9 : middleSlice 55 9 = (-618 : Int) := by
  change middleSlice 55 8 + middleFullBlock 64 = _
  rw [middleChunk05After8, middleB064] <;> decide

private theorem middleChunk05After10 : middleSlice 55 10 = (-673 : Int) := by
  change middleSlice 55 9 + middleFullBlock 65 = _
  rw [middleChunk05After9, middleB065] <;> decide

private theorem middleChunk05After11 : middleSlice 55 11 = (-728 : Int) := by
  change middleSlice 55 10 + middleFullBlock 66 = _
  rw [middleChunk05After10, middleB066] <;> decide

private theorem middleChunk05After12 : middleSlice 55 12 = (-784 : Int) := by
  change middleSlice 55 11 + middleFullBlock 67 = _
  rw [middleChunk05After11, middleB067] <;> decide

theorem middleChunk05Exact : middleSlice 55 13 = (-835 : Int) := by
  change middleSlice 55 12 + middleFullBlock 68 = _
  rw [middleChunk05After12, middleB068] <;> decide

end KTheta
