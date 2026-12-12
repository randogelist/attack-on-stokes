import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group02_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ ys).all checked = true := by
  simpa only [List.all_append, block12_checked, block13_checked, block14_checked, block15_checked, block16_checked, block17_checked, Bool.true_and] using hy

theorem group02_sum_tail (ys : List Piece) :
    ((block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ ys).map Piece.lower).sum =
      (-2270543178 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block12_sum, block13_sum, block14_sum, block15_sum, block16_sum, block17_sum] <;> omega

end KTheta.Large.RateCertificate
