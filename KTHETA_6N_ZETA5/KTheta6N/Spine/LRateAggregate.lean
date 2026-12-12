import KTheta6N.Spine.LRateGroup00
import KTheta6N.Spine.LRateGroup01
import KTheta6N.Spine.LRateGroup02
import KTheta6N.Spine.LRateGroup03
import KTheta6N.Spine.LRateGroup04
import KTheta6N.Spine.LRateGroup05
import KTheta6N.Spine.LRateGroup06
import KTheta6N.Spine.LRateGroup07

namespace KTheta.Large.RateCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
/-- The explicitly supplied rational pieces, before any analytic interpretation. -/
def suppliedPieces : List Piece :=
  block00 ++
  block01 ++
  block02 ++
  block03 ++
  block04 ++
  block05 ++
  block06 ++
  block07 ++
  block08 ++
  block09 ++
  block10 ++
  block11 ++
  block12 ++
  block13 ++
  block14 ++
  block15 ++
  block16 ++
  block17 ++
  block18 ++
  block19 ++
  block20 ++
  block21 ++
  block22 ++
  block23 ++
  block24 ++
  block25 ++
  block26 ++
  block27 ++
  block28 ++
  block29 ++
  block30 ++
  block31 ++
  block32 ++
  block33 ++
  block34 ++
  block35 ++
  block36 ++
  block37 ++
  block38 ++
  block39 ++
  block40 ++
  block41 ++
  block42 ++
  block43 ++
  block44 ++
  block45
theorem suppliedPieces_checked : suppliedPieces.all checked = true := by
  unfold suppliedPieces
  apply group00_checked_tail
  apply group01_checked_tail
  apply group02_checked_tail
  apply group03_checked_tail
  apply group04_checked_tail
  apply group05_checked_tail
  apply group06_checked_tail
  exact group07_checked

theorem suppliedPieces_lower_sum :
    (suppliedPieces.map Piece.lower).sum = roundedTotal := by
  have h0 : ((block00 ++ block01 ++ block02 ++ block03 ++ block04 ++ block05 ++ block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (-1735561334264 : ℤ) + ((block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group00_sum_tail (block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h1 : ((block06 ++ block07 ++ block08 ++ block09 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (11659394410 : ℤ) + ((block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group01_sum_tail (block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h2 : ((block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (-2270543178 : ℤ) + ((block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group02_sum_tail (block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h3 : ((block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (-1056217820 : ℤ) + ((block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group03_sum_tail (block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h4 : ((block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (528825368 : ℤ) + ((block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group04_sum_tail (block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h5 : ((block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (577321400 : ℤ) + ((block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group05_sum_tail (block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45))
  have h6 : ((block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum =
      (-618482308 : ℤ) + ((block42 ++ block43 ++ block44 ++ block45).map Piece.lower).sum := by
    simpa only [List.append_assoc] using (group06_sum_tail (block42 ++ block43 ++ block44 ++ block45))
  unfold suppliedPieces
  rw [h0, h1, h2, h3, h4, h5, h6, group07_sum, roundedTotal_eq] <;> norm_num
/-- This is a lower bound on the supplied rational numbers; identifying
    their sum with `profileRate` is a separate analytic obligation. -/
theorem supplied_rational_sum_lower :
    (-(1726166494686 : ℚ)) / 1000000000000 ≤
      (suppliedPieces.map (fun t => (t.num : ℚ) / (t.den : ℚ))).sum := by
  have h := lower_sum_le_pieces suppliedPieces suppliedPieces_checked
  rw [suppliedPieces_lower_sum, roundedTotal_eq] at h
  simpa only [Int.cast_neg, Int.cast_ofNat] using h
theorem supplied_rational_sum_strict :
    (-(86421 : ℚ)) / 50000 <
      (suppliedPieces.map (fun t => (t.num : ℚ) / (t.den : ℚ))).sum := by
  have hm : (-(86421 : ℚ)) / 50000 <
      (-(1726166494686 : ℚ)) / 1000000000000 := by norm_num
  exact lt_of_lt_of_le hm supplied_rational_sum_lower
end KTheta.Large.RateCertificate
