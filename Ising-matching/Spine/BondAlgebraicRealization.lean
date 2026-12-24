import Spine.BondNormalization

namespace IsingMatching

def axisVertex (R k : ℕ) : BondVertex R :=
  fun i => if i = 0 then ⟨R-k, by omega⟩ else ⟨R, by omega⟩

theorem BOND_AXIS_START (R : ℕ) :
    axisVertex R 0 = IsingCriticality.boxCenter 3 R := by
  funext i
  simp [axisVertex, IsingCriticality.boxCenter]

theorem BOND_AXIS_BOUNDARY (R : ℕ) :
    IsingCriticality.OnBoxBoundary 3 R (axisVertex R R) := by
  refine ⟨0, Or.inl ?_⟩
  simp [axisVertex]

theorem BOND_AXIS_EDGE (R k : ℕ) (hk : k < R) :
    (axisVertex R (k+1), axisVertex R k) ∈ bondEdges R := by
  unfold bondEdges IsingCriticality.boxEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨0, ?_, ?_⟩
  · simp [axisVertex]
    omega
  · intro j hj
    simp [axisVertex, hj]

theorem BOND_AXIS_ADJ (R k : ℕ) (hk : k < R) :
    (openGraph R (bondEdges R)).Adj (axisVertex R k) (axisVertex R (k+1)) := by
  refine ⟨?_, Or.inr (BOND_AXIS_EDGE R k hk)⟩
  intro he
  have hh := congrArg (fun x : BondVertex R => (x 0).val) he
  simp [axisVertex] at hh
  omega

theorem BOND_AXIS_REACHABLE (R k : ℕ) (hk : k ≤ R) :
    (openGraph R (bondEdges R)).Reachable (axisVertex R 0) (axisVertex R k) := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    exact (ih (by omega)).trans (BOND_AXIS_ADJ R k (by omega)).reachable

theorem BOND_FULL_CONNECTED (R : ℕ) : boundaryConnected R (bondEdges R) := by
  refine ⟨axisVertex R R, BOND_AXIS_BOUNDARY R, ?_⟩
  rw [← BOND_AXIS_START R]
  exact BOND_AXIS_REACHABLE R R le_rfl

theorem BOND_ONE (R : ℕ) : bondW R 1 = 1 :=
  BOND_ONE_OF_CONNECTED R (BOND_FULL_CONNECTED R)

theorem BOND_FINITE_ROOT_UNCONDITIONAL (n : ℕ) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, bondW (n+1) r = IsingCriticality.rootLevel n :=
  BOND_FINITE_ROOT_EXISTS n (BOND_ZERO (n+1) (by omega)) (BOND_ONE (n+1))

theorem BOND_INTERIOR_ROOT (n : ℕ) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, bondW (n+1) r = IsingCriticality.rootLevel n := by
  obtain ⟨r, hr, he⟩ := BOND_FINITE_ROOT_UNCONDITIONAL n
  have hl0 : 0 < IsingCriticality.rootLevel n := by unfold IsingCriticality.rootLevel; positivity
  have hl1 : IsingCriticality.rootLevel n < 1 := by
    unfold IsingCriticality.rootLevel
    apply (div_lt_iff₀ (by positivity)).mpr
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  refine ⟨r, ⟨?_, ?_⟩, he⟩
  · by_contra hn
    have h : r = 0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [h, BOND_ZERO (n+1) (by omega)] at he
    linarith
  · by_contra hn
    have h : r = 1 := le_antisymm hr.2 (le_of_not_gt hn)
    rw [h, BOND_ONE] at he
    linarith

noncomputable def selectedBondRoot (n : ℕ) : ℝ := Classical.choose (BOND_INTERIOR_ROOT n)
theorem selectedBondRoot_mem (n : ℕ) : selectedBondRoot n ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec (BOND_INTERIOR_ROOT n)).1
theorem selectedBondRoot_spec (n : ℕ) :
    bondW (n+1) (selectedBondRoot n) = IsingCriticality.rootLevel n :=
  (Classical.choose_spec (BOND_INTERIOR_ROOT n)).2
noncomputable def selectedBondActivity (n : ℕ) : ℝ :=
  IsingCriticality.activityOfProbability (selectedBondRoot n)
theorem BOND_ALGEBRAIC_ROOT_REALIZATION (n : ℕ) :
    bondF (n+1) (selectedBondActivity n) = 0 :=
  BOND_ACTIVITY_ROOT n _ (selectedBondRoot_mem n).1.le (selectedBondRoot_mem n).2
    (selectedBondRoot_spec n)
theorem BOND_ALGEBRAIC_ROOT_INVERSE (n : ℕ) :
    IsingCriticality.probabilityOfActivity (selectedBondActivity n) = selectedBondRoot n :=
  IsingCriticality.probability_activity_inverse (selectedBondRoot_mem n).2

end IsingMatching
