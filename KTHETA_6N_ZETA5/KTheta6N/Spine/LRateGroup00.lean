import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group00_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ ys).all checked = true := by
  simpa only [List.all_append, block00_checked, block01_checked, block02_checked, block03_checked, block04_checked, block05_checked, Bool.true_and] using hy

theorem group00_sum_tail (ys : List Piece) :
    ((block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ ys).map Piece.lower).sum =
      (-1735561334264 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block00_sum, block01_sum, block02_sum, block03_sum, block04_sum, block05_sum] <;> omega

end KTheta.Large.RateCertificate
