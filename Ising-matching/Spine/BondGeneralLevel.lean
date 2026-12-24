import Spine.BondSiegelFoundation
import Spine.OrderedRootCapstone
namespace IsingMatching
theorem BOND_GENERAL_LEVEL_ROOT (n j : ℕ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, bondW (n+1) r = orderedLevel j := by
  exact IsingCriticality.finiteRoot_exists (bondW (n+1)) j
    (BOND_OBSERVABLE_CONTINUOUS (n+1)).continuousOn
    (BOND_ZERO (n+1) (by omega)) (BOND_ONE (n+1))
noncomputable def generalBondRoot (n j : ℕ) : ℝ :=
  Classical.choose (BOND_GENERAL_LEVEL_ROOT n j)
theorem generalBondRoot_mem (n j : ℕ) : generalBondRoot n j ∈ Set.Icc (0 : ℝ) 1 :=
  (Classical.choose_spec (BOND_GENERAL_LEVEL_ROOT n j)).1
theorem generalBondRoot_spec (n j : ℕ) : bondW (n+1) (generalBondRoot n j) = orderedLevel j :=
  (Classical.choose_spec (BOND_GENERAL_LEVEL_ROOT n j)).2
theorem BOND_GENERAL_LEVEL_CROSSING (n j : ℕ)
    (hm : StrictMonoOn (bondW (n+1)) (Set.Icc 0 1))
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    generalBondRoot n j ≤ p ↔ orderedLevel j ≤ bondW (n+1) p := by
  rw [← generalBondRoot_spec n j]
  constructor
  · exact fun h => hm.monotoneOn (generalBondRoot_mem n j) hp h
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (hm hp (generalBondRoot_mem n j) (lt_of_not_ge hn))
end IsingMatching
