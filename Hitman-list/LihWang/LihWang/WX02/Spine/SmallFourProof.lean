import LihWang.WX02.Spine.SmallFourCols0
import LihWang.WX02.Spine.SmallFourCols10
import LihWang.WX02.Spine.SmallFourCols20
import LihWang.WX02.Spine.SmallFourCols30
import LihWang.WX02.Spine.SmallFourCols40
import LihWang.WX02.Spine.SmallFourCols50

/-! Order four. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Four

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem allColumns (j : ℕ) (hj : j < 53) : genOK j = true := by
  interval_cases j
  · exact cols0 0 (by decide)
  · exact cols0 1 (by decide)
  · exact cols0 2 (by decide)
  · exact cols0 3 (by decide)
  · exact cols0 4 (by decide)
  · exact cols0 5 (by decide)
  · exact cols0 6 (by decide)
  · exact cols0 7 (by decide)
  · exact cols0 8 (by decide)
  · exact cols0 9 (by decide)
  · exact cols10 0 (by decide)
  · exact cols10 1 (by decide)
  · exact cols10 2 (by decide)
  · exact cols10 3 (by decide)
  · exact cols10 4 (by decide)
  · exact cols10 5 (by decide)
  · exact cols10 6 (by decide)
  · exact cols10 7 (by decide)
  · exact cols10 8 (by decide)
  · exact cols10 9 (by decide)
  · exact cols20 0 (by decide)
  · exact cols20 1 (by decide)
  · exact cols20 2 (by decide)
  · exact cols20 3 (by decide)
  · exact cols20 4 (by decide)
  · exact cols20 5 (by decide)
  · exact cols20 6 (by decide)
  · exact cols20 7 (by decide)
  · exact cols20 8 (by decide)
  · exact cols20 9 (by decide)
  · exact cols30 0 (by decide)
  · exact cols30 1 (by decide)
  · exact cols30 2 (by decide)
  · exact cols30 3 (by decide)
  · exact cols30 4 (by decide)
  · exact cols30 5 (by decide)
  · exact cols30 6 (by decide)
  · exact cols30 7 (by decide)
  · exact cols30 8 (by decide)
  · exact cols30 9 (by decide)
  · exact cols40 0 (by decide)
  · exact cols40 1 (by decide)
  · exact cols40 2 (by decide)
  · exact cols40 3 (by decide)
  · exact cols40 4 (by decide)
  · exact cols40 5 (by decide)
  · exact cols40 6 (by decide)
  · exact cols40 7 (by decide)
  · exact cols40 8 (by decide)
  · exact cols40 9 (by decide)
  · exact cols50 0 (by decide)
  · exact cols50 1 (by decide)
  · exact cols50 2 (by decide)

private def covered (z : ℕ) : Bool :=
  (witness z).all fun a => decide (a.1 < 53)

private theorem coverage : (List.range 3).all covered = true := by decide +kernel

theorem verify : book.verify 181 0 3 = true := by
  unfold Graph.verify
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro k hk
    exact allNodes k (List.mem_range.mp hk)
  · intro z hz
    change book.rowOK 181 (0+z) = true
    rw [zero_add]
    unfold Graph.rowOK
    rw [Bool.and_eq_true]
    refine ⟨allControls z (List.mem_range.mp hz), List.all_eq_true.mpr ?_⟩
    intro a ha
    have hc := List.all_eq_true.mp coverage z hz
    unfold covered at hc
    exact allColumns _ (of_decide_eq_true (List.all_eq_true.mp hc a ha))

theorem row (L : SixReplay.WordValues) (h : Laws 4 L) (z : ℕ) (hz : z < 3) :
    Row 4 L z (fourControl (diag 4 L) z) := by
  have hh := book.row verify h z hz (y := fourControl (diag 4 L) z)
    (by rw [zero_add]; exact four_form L z hz)
  rwa [zero_add] at hh

end LihWang.WX02.SmallReplay.Four
end
