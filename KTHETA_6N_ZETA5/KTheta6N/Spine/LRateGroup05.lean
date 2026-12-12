import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group05_checked_tail (ys : List Piece) (hy : ys.all checked = true) :
    (block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ ys).all checked = true := by
  simpa only [List.all_append, block30_checked, block31_checked, block32_checked, block33_checked, block34_checked, block35_checked, Bool.true_and] using hy

theorem group05_sum_tail (ys : List Piece) :
    ((block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ ys).map Piece.lower).sum =
      (577321400 : ℤ) + (ys.map Piece.lower).sum := by
  simp only [List.map_append, List.sum_append, block30_sum, block31_sum, block32_sum, block33_sum, block34_sum, block35_sum] <;> omega

end KTheta.Large.RateCertificate
