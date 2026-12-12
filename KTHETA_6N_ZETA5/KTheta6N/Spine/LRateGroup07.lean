import KTheta6N.Spine.LRateSound

/-! Independent aggregation of existing kernel-checked blocks; candidate pending native verification. -/
namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem group07_checked : (block42 ++ block43 ++ block44 ++ block45).all checked = true := by
  simp only [List.all_append, block42_checked, block43_checked, block44_checked, block45_checked, Bool.true_and]

theorem group07_sum : ((block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum = (574541706 : ℤ) := by
  simp only [List.map_append, List.sum_append, block42_sum, block43_sum, block44_sum, block45_sum] <;> norm_num

end KTheta.Large.RateCertificate
