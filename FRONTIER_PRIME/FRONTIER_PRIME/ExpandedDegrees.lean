import FRONTIER_PRIME.ExpandedSplitting
import FRONTIER_PRIME.DegreeFactorization.Tower

namespace FrontierPrime.Expanded

theorem E06_closed : E06_DegreeFactorization := by
  unfold E06_DegreeFactorization
  rw [degreeK_eq]
  intro m n hm _ hn _ hc
  exact FrontierPrime.DF.degree_coprime (m := m) (n := n) (by omega) hn hc

end FrontierPrime.Expanded
