import Spine.BondSiegelFoundation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Topology
namespace IsingMatching
theorem BERNOULLI_PARAMETER_MONOTONE {E : Type*} [DecidableEq E]
    (S : Finset E) (f : Finset E → ℝ) (hf : Monotone f) :
    MonotoneOn (bernoulliExpectation S f) (Set.Icc 0 1) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro p hp q hq hpq
    rw [BERNOULLI_EXPECTATION_EMPTY, BERNOULLI_EXPECTATION_EMPTY]
  | @insert e S he ih =>
    intro p hp q hq hpq
    let g : Finset E → ℝ := fun A => f (insert e A)
    have hg : Monotone g := by
      intro A B hAB
      exact hf (Finset.insert_subset_insert e hAB)
    have hfp := ih f hf hp hq hpq
    have hgp := ih g hg hp hq hpq
    have hfg : bernoulliExpectation S f q ≤ bernoulliExpectation S g q := by
      apply BERNOULLI_EXPECTATION_MONO S f g q hq
      intro A hA
      exact hf (Finset.subset_insert e A)
    rw [BERNOULLI_EXPECTATION_INSERT S e he f p, BERNOULLI_EXPECTATION_INSERT S e he f q]
    change (1-p)*bernoulliExpectation S f p + p*bernoulliExpectation S g p ≤
      (1-q)*bernoulliExpectation S f q + q*bernoulliExpectation S g q
    calc
      _ ≤ (1-p)*bernoulliExpectation S f q + p*bernoulliExpectation S g q :=
        add_le_add (mul_le_mul_of_nonneg_left hfp (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left hgp hp.1)
      _ ≤ _ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hfg)]

theorem BOND_FINITE_MONOTONE (R : ℕ) (hR : 0 < R) :
    MonotoneOn (bondW R) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  rw [BOND_EXPECTATION_IDENTITY, BOND_EXPECTATION_IDENTITY]
  exact BERNOULLI_PARAMETER_MONOTONE (bondEdges R) (bondIndicator R)
    (BOND_INDICATOR_MONOTONE R) hp hq hpq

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
