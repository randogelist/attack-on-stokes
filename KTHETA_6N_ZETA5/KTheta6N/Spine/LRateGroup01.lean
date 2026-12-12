import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group01_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ ys).all checked = true := by
  simpa only [List.all_append, block06_checked, block07_checked, block08_checked, block09_checked, block10_checked, block11_checked, Bool.true_and] using hy

theorem group01_sum_tail (ys : List Piece) :
    ((block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ ys).map Piece.lower).sum =
      (11659394410 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block06_sum, block07_sum, block08_sum, block09_sum, block10_sum, block11_sum] <;> omega

end KTheta.Large.RateCertificate
