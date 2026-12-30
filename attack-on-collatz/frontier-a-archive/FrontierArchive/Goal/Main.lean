import FrontierArchive.Goal.Limits

/-!
Public interface for the frozen Frontier A goal. The sufficient certificate
and the actual operator's fixed-depth input remain explicit hypotheses.
The goal is represented both by exact epsilon quantifiers and by the real
supremum of nonempty tail infima. No finite witness is supplied here.
-/

namespace FrontierA

theorem DEPLOYED_GOAL_IFF_LIMINF_ZERO
    (a : ℕ → ℕ → ℝ) (hMass : ProbabilityMasses a) :
    Goal a ↔ sequentialLiminf (envelope a) = 0 := by
  exact cofinal_epsilon_iff_liminf_zero (envelope a)
    (fun X => (envelope_probability a hMass X).1)
    (fun X => (envelope_probability a hMass X).2)

theorem DEPLOYED_GOAL_FROM_TAIL
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hMass : ProbabilityMasses a)
    (hFixed : FixedDepthZero a)
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate a (envelope a) ε δ) :
    sequentialLiminf (envelope a) = 0 := by
  exact (DEPLOYED_GOAL_IFF_LIMINF_ZERO a hMass).1
    (goal_of_tail_certificate a ε δ hFixed hε hδ hTail)

theorem DEPLOYED_INTERCHANGE_FROM_TAIL
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hMass : ProbabilityMasses a)
    (hFixed : ∀ k, sequentialLiminf (a k) = 0)
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate a (envelope a) ε δ) :
    LiminfInterchangeGoal a := by
  have hFixedEpsilon : FixedDepthZero a :=
    (fixed_liminf_zero_iff_fixed_cofinal_epsilon a
      (fun k X => (hMass k X).1) (fun k X => (hMass k X).2)).1 hFixed
  exact (liminf_interchange_iff_envelope_liminf_zero a
    (fun k X => (hMass k X).1) (fun k X => (hMass k X).2) hFixed).2
      (DEPLOYED_GOAL_FROM_TAIL a ε δ hMass hFixedEpsilon hε hδ hTail)

theorem DEPLOYED_SUPERDYADIC_GOAL
    (a : ℕ → ℕ → ℝ) (ε δ : ℕ → ℝ)
    (hMass : ProbabilityMasses a)
    (hFixedLane : ∀ K, CofinalEpsilonZero (fun j => a K (superdyadic j)))
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTailLane : ∀ K : ℕ, 1 ≤ K → ∃ J₀ : ℕ, ∀ j : ℕ, J₀ ≤ j →
      envelope a (superdyadic j) - a K (superdyadic j) ≤ ε K + δ j) :
    sequentialLiminf (envelope a) = 0 := by
  exact (DEPLOYED_GOAL_IFF_LIMINF_ZERO a hMass).1
    (goal_of_superdyadic_tail a ε δ hFixedLane hε hδ hTailLane)

/-- Instantiate State with the chosen measure space, Q with the actual
operator, source with the original cutoff measures, and atDagger with their
dagger-mass evaluation. This definition makes no distributional assumption.
-/
def operatorMass {State : Type*}
    (Q : State → State) (source : ℕ → State) (atDagger : State → ℝ)
    (k X : ℕ) : ℝ :=
  atDagger ((Q^[k]) (source X))

theorem DEPLOYED_OPERATOR_GOAL {State : Type*}
    (Q : State → State) (source : ℕ → State) (atDagger : State → ℝ)
    (ε δ : ℕ → ℝ)
    (hMass : ProbabilityMasses (operatorMass Q source atDagger))
    (hFixed : FixedDepthZero (operatorMass Q source atDagger))
    (hε : Vanishes ε) (hδ : Vanishes δ)
    (hTail : EventualTailCertificate (operatorMass Q source atDagger)
      (envelope (operatorMass Q source atDagger)) ε δ) :
    sequentialLiminf (fun X => ⨆ k : ℕ,
      atDagger ((Q^[k]) (source X))) = 0 := by
  exact DEPLOYED_GOAL_FROM_TAIL (operatorMass Q source atDagger)
    ε δ hMass hFixed hε hδ hTail

end FrontierA

#print axioms FrontierA.DEPLOYED_GOAL_IFF_LIMINF_ZERO
#print axioms FrontierA.DEPLOYED_GOAL_FROM_TAIL
#print axioms FrontierA.DEPLOYED_INTERCHANGE_FROM_TAIL
#print axioms FrontierA.DEPLOYED_SUPERDYADIC_GOAL
#print axioms FrontierA.DEPLOYED_OPERATOR_GOAL

#print axioms FrontierA.diagonal_probability
#print axioms FrontierA.diagonal_absorbing
#print axioms FrontierA.diagonal_fixedDepth
#print axioms FrontierA.diagonal_envelope
#print axioms FrontierA.fixed_depth_zero_does_not_imply_goal
