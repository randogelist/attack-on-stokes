import Spine.BondAnalyticalBridge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

open scoped BigOperators
namespace IsingMatching
abbrev BondVertex (R : ℕ) := IsingCriticality.BoxVertex 3 (2 * R + 1)
def bondEdges (R : ℕ) := IsingCriticality.boxEdges 3 (2 * R + 1)
def openGraph (R : ℕ) (A : Finset (BondVertex R × BondVertex R)) :
    SimpleGraph (BondVertex R) where
  Adj x y := x ≠ y ∧ ((x,y) ∈ A ∨ (y,x) ∈ A)
  symm := by
    constructor
    intro x y h
    exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless := by
    constructor
    intro x h
    exact h.1 rfl
def boundaryConnected (R : ℕ) (A : Finset (BondVertex R × BondVertex R)) : Prop :=
  ∃ x : BondVertex R, IsingCriticality.OnBoxBoundary 3 R x ∧
    (openGraph R A).Reachable (IsingCriticality.boxCenter 3 R) x
noncomputable def bondZ (R : ℕ) (v : ℝ) : ℝ :=
  (1+v) ^ (bondEdges R).card
noncomputable def bondC (R : ℕ) (v : ℝ) : ℝ := by
  classical
  exact ∑ A ∈ (bondEdges R).powerset, if boundaryConnected R A then v ^ A.card else 0
noncomputable def bondW (R : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ A ∈ (bondEdges R).powerset, if boundaryConnected R A then
    p ^ A.card * (1-p) ^ ((bondEdges R).card-A.card) else 0
theorem BOND_PARTITION_POS (R : ℕ) (v : ℝ) (hv : 0 ≤ v) : 0 < bondZ R v := by
  unfold bondZ
  exact pow_pos (by linarith) _
theorem BOND_OBSERVABLE_NONNEG (R : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    0 ≤ bondW R p := by
  classical
  unfold bondW
  apply Finset.sum_nonneg
  intro A hA
  split_ifs
  · exact mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)
  · exact le_rfl
theorem BOND_OBSERVABLE_CONTINUOUS (R : ℕ) : Continuous (bondW R) := by
  classical
  unfold bondW
  apply continuous_finsetSum
  intro A hA
  split_ifs
  · exact (continuous_id.pow _).mul ((continuous_const.sub continuous_id).pow _)
  · exact continuous_const
theorem BOND_ACTIVITY_COORDINATE (R : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    bondW R (IsingCriticality.probabilityOfActivity v) = bondC R v / bondZ R v := by
  classical
  have hd : 1 + v ≠ 0 := by linarith
  have he : 1 - IsingCriticality.probabilityOfActivity v = 1 / (1+v) := by
    unfold IsingCriticality.probabilityOfActivity
    field_simp
    <;> ring
  unfold bondW bondC bondZ
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro A hA
  split_ifs
  · rw [he, IsingCriticality.probabilityOfActivity, div_pow, div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_add]
    rw [Nat.add_sub_of_le (Finset.card_le_card (Finset.mem_powerset.mp hA))]
  · simp
end IsingMatching
