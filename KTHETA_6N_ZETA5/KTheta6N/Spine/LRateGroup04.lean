import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group04_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ ys).all checked = true := by
  simpa only [List.all_append, block24_checked, block25_checked, block26_checked, block27_checked, block28_checked, block29_checked, Bool.true_and] using hy

theorem group04_sum_tail (ys : List Piece) :
    ((block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ ys).map Piece.lower).sum =
      (528825368 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block24_sum, block25_sum, block26_sum, block27_sum, block28_sum, block29_sum] <;> omega

end KTheta.Large.RateCertificate
