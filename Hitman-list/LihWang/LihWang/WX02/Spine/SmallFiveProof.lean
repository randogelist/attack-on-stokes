import LihWang.WX02.Spine.SmallFiveCols53
import LihWang.WX02.Spine.SmallFiveCols63
import LihWang.WX02.Spine.SmallFiveCols73
import LihWang.WX02.Spine.SmallFiveCols83
import LihWang.WX02.Spine.SmallFiveCols93
import LihWang.WX02.Spine.SmallFiveCols103
import LihWang.WX02.Spine.SmallFiveCols113
import LihWang.WX02.Spine.SmallFiveCols123

/-! Order five. Every lookup is checked against the supplied word. -/
noncomputable section
namespace LihWang.WX02.SmallReplay.Five

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

private theorem allColumns (j : ℕ) (hl : 53 ≤ j) (hj : j < 131) : genOK j = true := by
  interval_cases j
  · exact cols53 0 (by decide)
  · exact cols53 1 (by decide)
  · exact cols53 2 (by decide)
  · exact cols53 3 (by decide)
  · exact cols53 4 (by decide)
  · exact cols53 5 (by decide)
  · exact cols53 6 (by decide)
  · exact cols53 7 (by decide)
  · exact cols53 8 (by decide)
  · exact cols53 9 (by decide)
  · exact cols63 0 (by decide)
  · exact cols63 1 (by decide)
  · exact cols63 2 (by decide)
  · exact cols63 3 (by decide)
  · exact cols63 4 (by decide)
  · exact cols63 5 (by decide)
  · exact cols63 6 (by decide)
  · exact cols63 7 (by decide)
  · exact cols63 8 (by decide)
  · exact cols63 9 (by decide)
  · exact cols73 0 (by decide)
  · exact cols73 1 (by decide)
  · exact cols73 2 (by decide)
  · exact cols73 3 (by decide)
  · exact cols73 4 (by decide)
  · exact cols73 5 (by decide)
  · exact cols73 6 (by decide)
  · exact cols73 7 (by decide)
  · exact cols73 8 (by decide)
  · exact cols73 9 (by decide)
  · exact cols83 0 (by decide)
  · exact cols83 1 (by decide)
  · exact cols83 2 (by decide)
  · exact cols83 3 (by decide)
  · exact cols83 4 (by decide)
  · exact cols83 5 (by decide)
  · exact cols83 6 (by decide)
  · exact cols83 7 (by decide)
  · exact cols83 8 (by decide)
  · exact cols83 9 (by decide)
  · exact cols93 0 (by decide)
  · exact cols93 1 (by decide)
  · exact cols93 2 (by decide)
  · exact cols93 3 (by decide)
  · exact cols93 4 (by decide)
  · exact cols93 5 (by decide)
  · exact cols93 6 (by decide)
  · exact cols93 7 (by decide)
  · exact cols93 8 (by decide)
  · exact cols93 9 (by decide)
  · exact cols103 0 (by decide)
  · exact cols103 1 (by decide)
  · exact cols103 2 (by decide)
  · exact cols103 3 (by decide)
  · exact cols103 4 (by decide)
  · exact cols103 5 (by decide)
  · exact cols103 6 (by decide)
  · exact cols103 7 (by decide)
  · exact cols103 8 (by decide)
  · exact cols103 9 (by decide)
  · exact cols113 0 (by decide)
  · exact cols113 1 (by decide)
  · exact cols113 2 (by decide)
  · exact cols113 3 (by decide)
  · exact cols113 4 (by decide)
  · exact cols113 5 (by decide)
  · exact cols113 6 (by decide)
  · exact cols113 7 (by decide)
  · exact cols113 8 (by decide)
  · exact cols113 9 (by decide)
  · exact cols123 0 (by decide)
  · exact cols123 1 (by decide)
  · exact cols123 2 (by decide)
  · exact cols123 3 (by decide)
  · exact cols123 4 (by decide)
  · exact cols123 5 (by decide)
  · exact cols123 6 (by decide)
  · exact cols123 7 (by decide)

private def covered (z : ℕ) : Bool :=
  (witness (3+z)).all fun a => decide (53 ≤ a.1 ∧ a.1 < 131)

private theorem coverage : (List.range 4).all covered = true := by decide +kernel

theorem verify : book.verify 251 3 4 = true := by
  unfold Graph.verify
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · intro k hk
    exact allNodes k (List.mem_range.mp hk)
  · intro z hz
    change book.rowOK 251 (3+z) = true
    unfold Graph.rowOK
    rw [Bool.and_eq_true]
    refine ⟨allControls z (List.mem_range.mp hz), List.all_eq_true.mpr ?_⟩
    intro a ha
    have hc := List.all_eq_true.mp coverage z hz
    unfold covered at hc
    obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp hc a ha)
    exact allColumns _ hl hu

theorem row (L : SixReplay.WordValues) (h : Laws 5 L) (z : ℕ) (hz : z < 4) :
    Row 5 L (3+z) (fiveControl (diag 5 L) z) := by
  exact book.row verify h z hz (five_form L z hz)

end LihWang.WX02.SmallReplay.Five
end
