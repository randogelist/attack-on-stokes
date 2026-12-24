import Spine.BondSiegelHomotopy
import Spine.BondFactorization

namespace IsingMatching

/-- Algebraic branch interface; analytic and arithmetic bounds remain separate. -/
def BondInverseBranch (R : ℕ) (u : ℚ) (Phi : ℝ → ℝ) : Prop :=
  Phi 0 = (u : ℝ) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Phi z) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1,
    bondF R (Phi z) = (1-z) * bondF R (u : ℝ))

theorem BOND_BRANCH_TERMINAL_CROSSING (R : ℕ) (u : ℚ)
    (Phi : ℝ → ℝ) (h : BondInverseBranch R u Phi) :
    bondW R (IsingCriticality.probabilityOfActivity (Phi 1)) =
      1 / ((R : ℝ)+1) := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hz := h.2.2 1 h1
  simp at hz
  exact (BOND_F_ZERO_IFF R (Phi 1) (h.2.1 1 h1)).mp hz

theorem BOND_BRANCH_TERMINAL_UNIQUE (n : ℕ) (u : ℚ)
    (Phi : ℝ → ℝ) (h : BondInverseBranch (n+1) u Phi)
    (hm : StrictMonoOn (bondW (n+1)) (Set.Icc 0 1)) :
    IsingCriticality.probabilityOfActivity (Phi 1) = selectedBondRoot n := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hp := IsingCriticality.probabilityOfActivity_mem_Ico (h.2.1 1 h1)
  apply BOND_FINITE_ROOT_UNIQUE n hm ⟨hp.1, hp.2.le⟩
    ⟨(selectedBondRoot_mem n).1.le, (selectedBondRoot_mem n).2.le⟩
  · have hc := BOND_BRANCH_TERMINAL_CROSSING (n+1) u Phi h
    unfold IsingCriticality.rootLevel
    push_cast at hc
    convert hc using 1 <;> ring
  · exact selectedBondRoot_spec n

end IsingMatching
