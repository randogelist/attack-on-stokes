import Spine.BondAlgebraicRealization
import Spine.BondFactorization
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Topology
namespace IsingMatching

theorem FINITE_PIVOTAL_EXISTS {E : Type*} [DecidableEq E]
    (S : Finset E) (event : Finset E → Prop)
    (hzero : ¬ event ∅) (hfull : event S) :
    ∃ A : Finset E, ∃ e : E, A ⊆ S ∧ e ∈ S ∧ e ∉ A ∧
      ¬ event A ∧ event (insert e A) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (hzero hfull).elim
  | @insert e S he ih =>
    by_cases hs : event S
    · obtain ⟨A,a,hA,ha,hna,h0,h1⟩ := ih hs
      exact ⟨A,a,hA.trans (Finset.subset_insert _ _),
        Finset.mem_insert_of_mem ha,hna,h0,h1⟩
    · exact ⟨S,e,Finset.subset_insert _ _,Finset.mem_insert_self _ _,he,hs,hfull⟩

theorem BOND_PIVOTAL_EXISTS (R : ℕ) (hR : 0 < R) :
    ∃ A : Finset (BondVertex R × BondVertex R), ∃ e : BondVertex R × BondVertex R,
      A ⊆ bondEdges R ∧ e ∈ bondEdges R ∧ e ∉ A ∧
      ¬ boundaryConnected R A ∧ boundaryConnected R (insert e A) :=
  FINITE_PIVOTAL_EXISTS (bondEdges R) (boundaryConnected R)
    (BOND_EMPTY_DISCONNECTED R hR) (BOND_FULL_CONNECTED R)

theorem BOND_OPEN_GRAPH_MONO (R : ℕ)
    {A B : Finset (BondVertex R × BondVertex R)} (hAB : A ⊆ B) :
    openGraph R A ≤ openGraph R B := by
  intro x y h
  exact ⟨h.1,h.2.imp (fun hxy => hAB hxy) (fun hyx => hAB hyx)⟩

theorem BOND_CONNECTIVITY_MONO (R : ℕ)
    {A B : Finset (BondVertex R × BondVertex R)} (hAB : A ⊆ B)
    (hA : boundaryConnected R A) : boundaryConnected R B := by
  obtain ⟨x,hx,hr⟩ := hA
  exact ⟨x,hx,hr.mono (BOND_OPEN_GRAPH_MONO R hAB)⟩

noncomputable def bondIndicator (R : ℕ) (A : Finset (BondVertex R × BondVertex R)) : ℝ := by
  classical
  exact if boundaryConnected R A then 1 else 0
noncomputable def bondEdgeDifference (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) : ℝ :=
  bondIndicator R (insert e A) - bondIndicator R A

theorem BOND_EDGE_DIFFERENCE_NONNEG (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) : 0 ≤ bondEdgeDifference R A e := by
  classical
  unfold bondEdgeDifference bondIndicator
  by_cases h : boundaryConnected R A
  · have hi := BOND_CONNECTIVITY_MONO R (Finset.subset_insert e A) h
    simp [h,hi]
  · by_cases hi : boundaryConnected R (insert e A) <;> simp [h,hi]

theorem BOND_PIVOTAL_DIFFERENCE (R : ℕ) (A : Finset (BondVertex R × BondVertex R))
    (e : BondVertex R × BondVertex R) (hzero : ¬ boundaryConnected R A)
    (hone : boundaryConnected R (insert e A)) : bondEdgeDifference R A e = 1 := by
  classical
  simp [bondEdgeDifference,bondIndicator,hzero,hone]

theorem BOND_CONFIGURATION_WEIGHT_POS (m k : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    0 < p^k * (1-p)^(m-k) :=
  mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)

end IsingMatching
