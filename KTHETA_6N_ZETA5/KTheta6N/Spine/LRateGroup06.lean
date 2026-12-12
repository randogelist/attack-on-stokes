import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group06_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ ys).all checked = true := by
  simpa only [List.all_append, block36_checked, block37_checked, block38_checked, block39_checked, block40_checked, block41_checked, Bool.true_and] using hy

theorem group06_sum_tail (ys : List Piece) :
    ((block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ ys).map Piece.lower).sum =
      (-618482308 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block36_sum, block37_sum, block38_sum, block39_sum, block40_sum, block41_sum] <;> omega

end KTheta.Large.RateCertificate
