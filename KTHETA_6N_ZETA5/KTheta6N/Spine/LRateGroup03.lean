import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group03_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ ys).all checked = true := by
  simpa only [List.all_append, block18_checked, block19_checked, block20_checked, block21_checked, block22_checked, block23_checked, Bool.true_and] using hy

theorem group03_sum_tail (ys : List Piece) :
    ((block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ ys).map Piece.lower).sum =
      (-1056217820 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block18_sum, block19_sum, block20_sum, block21_sum, block22_sum, block23_sum] <;> omega

end KTheta.Large.RateCertificate
