import Spine.BondSiegelFoundation
import Mathlib.Analysis.Calculus.MeanValue
open Filter Topology
namespace IsingMatching
theorem BOND_FINITE_MONOTONE (R : ℕ) (hR : 0 < R) :
    MonotoneOn (bondW R) (Set.Icc 0 1) := by
  apply (Convex.strictMonoOn_of_deriv_pos (convex_Icc (0:ℝ) 1) (BOND_OBSERVABLE_CONTINUOUS R).continuousOn ?_).monotoneOn
  intro p hp
  rw [interior_Icc] at hp
  exact BOND_DERIVATIVE_POS R hR p hp

theorem BOND_SELECTED_ROOT_CONVERGENCE (theta : ℝ → ℝ)
    (hm : MonotoneOn theta (Set.Icc 0 1))
    (hone : theta 1 = 1)
    (hpc0 : 0 < IsingCriticality.pcInf theta)
    (hpc1 : IsingCriticality.pcInf theta < 1)
    (hsub : ∀ p : ℝ, 0 < p → p < IsingCriticality.pcInf theta →
      ∃ K : ℝ, ∀ᶠ n in atTop, bondW (n+1) p ≤ K / ((n:ℝ)+2)^2)
    (hdom : ∀ n p, p ∈ Set.Icc 0 1 → theta p ≤ bondW (n+1) p) :
    Tendsto selectedBondRoot atTop (𝓝 (IsingCriticality.pcInf theta)) := by
  apply IsingCriticality.finiteRoots_tendsto_pcInf (fun n => bondW (n+1)) theta selectedBondRoot hm
  · exact ⟨1, by norm_num, by rw [hone]; norm_num⟩
  · exact hpc0
  · exact hpc1
  · intro n
    exact ⟨(selectedBondRoot_mem n).1.le,(selectedBondRoot_mem n).2.le⟩
  · intro n
    exact BOND_FINITE_MONOTONE (n+1) (by omega)
  · exact selectedBondRoot_spec
  · exact hsub
  · exact hdom
end IsingMatching
