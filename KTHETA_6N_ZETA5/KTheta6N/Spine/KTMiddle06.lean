import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB069 : middleFullBlock 69 = (-54 : Int) := by decide +kernel
private theorem middleB070 : middleFullBlock 70 = (-50 : Int) := by decide +kernel
private theorem middleB071 : middleFullBlock 71 = (-45 : Int) := by decide +kernel
private theorem middleB072 : middleFullBlock 72 = (-49 : Int) := by decide +kernel
private theorem middleB073 : middleFullBlock 73 = (-48 : Int) := by decide +kernel
private theorem middleB074 : middleFullBlock 74 = (-47 : Int) := by decide +kernel
private theorem middleB075 : middleFullBlock 75 = (-43 : Int) := by decide +kernel
private theorem middleB076 : middleFullBlock 76 = (-44 : Int) := by decide +kernel
private theorem middleB077 : middleFullBlock 77 = (-41 : Int) := by decide +kernel
private theorem middleB078 : middleFullBlock 78 = (-44 : Int) := by decide +kernel
private theorem middleB079 : middleFullBlock 79 = (-42 : Int) := by decide +kernel
private theorem middleB080 : middleFullBlock 80 = (-43 : Int) := by decide +kernel
private theorem middleB081 : middleFullBlock 81 = (-39 : Int) := by decide +kernel

private theorem middleChunk06Start : middleSlice 68 0 = (0 : Int) := rfl

private theorem middleChunk06After1 : middleSlice 68 1 = (-54 : Int) := by
  change middleSlice 68 0 + middleFullBlock 69 = _
  rw [middleChunk06Start, middleB069] <;> decide

private theorem middleChunk06After2 : middleSlice 68 2 = (-104 : Int) := by
  change middleSlice 68 1 + middleFullBlock 70 = _
  rw [middleChunk06After1, middleB070] <;> decide

private theorem middleChunk06After3 : middleSlice 68 3 = (-149 : Int) := by
  change middleSlice 68 2 + middleFullBlock 71 = _
  rw [middleChunk06After2, middleB071] <;> decide

private theorem middleChunk06After4 : middleSlice 68 4 = (-198 : Int) := by
  change middleSlice 68 3 + middleFullBlock 72 = _
  rw [middleChunk06After3, middleB072] <;> decide

private theorem middleChunk06After5 : middleSlice 68 5 = (-246 : Int) := by
  change middleSlice 68 4 + middleFullBlock 73 = _
  rw [middleChunk06After4, middleB073] <;> decide

private theorem middleChunk06After6 : middleSlice 68 6 = (-293 : Int) := by
  change middleSlice 68 5 + middleFullBlock 74 = _
  rw [middleChunk06After5, middleB074] <;> decide

private theorem middleChunk06After7 : middleSlice 68 7 = (-336 : Int) := by
  change middleSlice 68 6 + middleFullBlock 75 = _
  rw [middleChunk06After6, middleB075] <;> decide

private theorem middleChunk06After8 : middleSlice 68 8 = (-380 : Int) := by
  change middleSlice 68 7 + middleFullBlock 76 = _
  rw [middleChunk06After7, middleB076] <;> decide

private theorem middleChunk06After9 : middleSlice 68 9 = (-421 : Int) := by
  change middleSlice 68 8 + middleFullBlock 77 = _
  rw [middleChunk06After8, middleB077] <;> decide

private theorem middleChunk06After10 : middleSlice 68 10 = (-465 : Int) := by
  change middleSlice 68 9 + middleFullBlock 78 = _
  rw [middleChunk06After9, middleB078] <;> decide

private theorem middleChunk06After11 : middleSlice 68 11 = (-507 : Int) := by
  change middleSlice 68 10 + middleFullBlock 79 = _
  rw [middleChunk06After10, middleB079] <;> decide

private theorem middleChunk06After12 : middleSlice 68 12 = (-550 : Int) := by
  change middleSlice 68 11 + middleFullBlock 80 = _
  rw [middleChunk06After11, middleB080] <;> decide

theorem middleChunk06Exact : middleSlice 68 13 = (-589 : Int) := by
  change middleSlice 68 12 + middleFullBlock 81 = _
  rw [middleChunk06After12, middleB081] <;> decide

end KTheta
