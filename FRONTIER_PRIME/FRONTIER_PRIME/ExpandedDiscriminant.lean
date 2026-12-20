import FRONTIER_PRIME.ExpandedSplitting
import FRONTIER_PRIME.DiscriminantBound.Log

namespace FrontierPrime.Expanded

theorem E07_closed : E07_DiscriminantBound := by
  unfold E07_DiscriminantBound
  rw [logDiscK_eq, degreeK_eq]
  refine ⟨2, by norm_num, ?_⟩
  intro m n hm _ hn _ _
  exact FrontierPrime.DB.log_discr_uniform (m := m) (n := n) (by omega) hn

end FrontierPrime.Expanded
