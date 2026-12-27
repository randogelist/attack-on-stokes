import LihWang.WX02.Spine.TableNodes
import LihWang.WX02.Spine.TableColumns0
import LihWang.WX02.Spine.TableColumns1
import LihWang.WX02.Spine.TableColumns2
import LihWang.WX02.Spine.TableColumns3

/-! Generated from the r8 word catalogue. The proof checks each witness against the defining equations. -/
noncomputable section
namespace LihWang.WX02.SixReplay

set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

open Reduction

private theorem allColumns (q : ℕ) (hq : q < 4) : (usedGenerators q).all (genOK q) = true := by
  interval_cases q
  · exact columns0
  · exact columns1
  · exact columns2
  · exact columns3

theorem tableIdentities : TableIdentities := by
  apply tables_of_replay
  · intro p hp L h
    have hq : block p < 4 := by unfold block; omega
    exact book.sound hq h (allNodes (block p) hq) _ _ (allControls p hp)
  · intro q hq g hg L h
    exact book.sound hq h (allNodes q hq) _ _ (List.all_eq_true.mp (allColumns q hq) g hg)

end LihWang.WX02.SixReplay
end
