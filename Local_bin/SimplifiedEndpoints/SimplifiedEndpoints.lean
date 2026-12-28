import CrownMain
import RawSearch
import MatrixObstruction
import IsingCriticality
import QQRH
import SimplifiedZeta

/-- Every wedge through slope 13 is excluded exactly when the slope-13 wedge is. -/
theorem QQRH.through_thirteen_iff :
    (∀ m : ℝ, m ≤ 13 → _root_.QQRH m) ↔ _root_.QQRH 13 :=
  ⟨fun h => h 13 le_rfl, fun h _ hm => RHMaster.qqrh_mono hm h⟩
