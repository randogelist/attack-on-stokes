import KTheta6N.Spine.KTMiddleCore

namespace KTheta

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem middleB001 : middleFullBlock 1 = (-3539641 : Int) := by decide +kernel
private theorem middleB002 : middleFullBlock 2 = (-696507 : Int) := by decide +kernel
private theorem middleB003 : middleFullBlock 3 = (-247681 : Int) := by decide +kernel
private theorem middleB004 : middleFullBlock 4 = (-115388 : Int) := by decide +kernel
private theorem middleB005 : middleFullBlock 5 = (-62890 : Int) := by decide +kernel
private theorem middleB006 : middleFullBlock 6 = (-37998 : Int) := by decide +kernel
private theorem middleB007 : middleFullBlock 7 = (-24696 : Int) := by decide +kernel
private theorem middleB008 : middleFullBlock 8 = (-16952 : Int) := by decide +kernel
private theorem middleB009 : middleFullBlock 9 = (-12138 : Int) := by decide +kernel
private theorem middleB010 : middleFullBlock 10 = (-8988 : Int) := by decide +kernel
private theorem middleB011 : middleFullBlock 11 = (-6844 : Int) := by decide +kernel
private theorem middleB012 : middleFullBlock 12 = (-5333 : Int) := by decide +kernel
private theorem middleB013 : middleFullBlock 13 = (-4237 : Int) := by decide +kernel
private theorem middleB014 : middleFullBlock 14 = (-3424 : Int) := by decide +kernel

private theorem middleChunk01Start : middleSlice 0 0 = (0 : Int) := rfl

private theorem middleChunk01After1 : middleSlice 0 1 = (-3539641 : Int) := by
  change middleSlice 0 0 + middleFullBlock 1 = _
  rw [middleChunk01Start, middleB001] <;> decide

private theorem middleChunk01After2 : middleSlice 0 2 = (-4236148 : Int) := by
  change middleSlice 0 1 + middleFullBlock 2 = _
  rw [middleChunk01After1, middleB002] <;> decide

private theorem middleChunk01After3 : middleSlice 0 3 = (-4483829 : Int) := by
  change middleSlice 0 2 + middleFullBlock 3 = _
  rw [middleChunk01After2, middleB003] <;> decide

private theorem middleChunk01After4 : middleSlice 0 4 = (-4599217 : Int) := by
  change middleSlice 0 3 + middleFullBlock 4 = _
  rw [middleChunk01After3, middleB004] <;> decide

private theorem middleChunk01After5 : middleSlice 0 5 = (-4662107 : Int) := by
  change middleSlice 0 4 + middleFullBlock 5 = _
  rw [middleChunk01After4, middleB005] <;> decide

private theorem middleChunk01After6 : middleSlice 0 6 = (-4700105 : Int) := by
  change middleSlice 0 5 + middleFullBlock 6 = _
  rw [middleChunk01After5, middleB006] <;> decide

private theorem middleChunk01After7 : middleSlice 0 7 = (-4724801 : Int) := by
  change middleSlice 0 6 + middleFullBlock 7 = _
  rw [middleChunk01After6, middleB007] <;> decide

private theorem middleChunk01After8 : middleSlice 0 8 = (-4741753 : Int) := by
  change middleSlice 0 7 + middleFullBlock 8 = _
  rw [middleChunk01After7, middleB008] <;> decide

private theorem middleChunk01After9 : middleSlice 0 9 = (-4753891 : Int) := by
  change middleSlice 0 8 + middleFullBlock 9 = _
  rw [middleChunk01After8, middleB009] <;> decide

private theorem middleChunk01After10 : middleSlice 0 10 = (-4762879 : Int) := by
  change middleSlice 0 9 + middleFullBlock 10 = _
  rw [middleChunk01After9, middleB010] <;> decide

private theorem middleChunk01After11 : middleSlice 0 11 = (-4769723 : Int) := by
  change middleSlice 0 10 + middleFullBlock 11 = _
  rw [middleChunk01After10, middleB011] <;> decide

private theorem middleChunk01After12 : middleSlice 0 12 = (-4775056 : Int) := by
  change middleSlice 0 11 + middleFullBlock 12 = _
  rw [middleChunk01After11, middleB012] <;> decide

private theorem middleChunk01After13 : middleSlice 0 13 = (-4779293 : Int) := by
  change middleSlice 0 12 + middleFullBlock 13 = _
  rw [middleChunk01After12, middleB013] <;> decide

theorem middleChunk01Exact : middleSlice 0 14 = (-4782717 : Int) := by
  change middleSlice 0 13 + middleFullBlock 14 = _
  rw [middleChunk01After13, middleB014] <;> decide

end KTheta
