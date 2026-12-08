import AttackOnCollatz.AHVRSupportFrontierAClosure27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Under Collatz the saturated bad-uncovered support is empty, hence its
normalized harmonic mass is zero at every cutoff. -/
theorem cofinalSaturatedBadUncoveredHarmonicSmall27_of_collatzConjecture
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) :
    CofinalSaturatedBadUncoveredHarmonicSmall27 C := by
  intro ε hε N₀
  refine ⟨N₀, le_rfl, ?_⟩
  have hempty :
      BadUncoveredSaturation27 C = (fun _ : ℕ => False) := by
    funext n
    apply propext
    constructor
    · intro hsaturation
      have hbad := rootBad_of_badUncoveredSaturation27 C hsaturation
      exact False.elim (hbad.2 (hCollatz n hbad.1))
    · intro hfalse
      exact False.elim hfalse
  rw [hempty]
  rw [DaggerMazur.density_false]
  exact hε

/-- Exact conditional density equivalence for one locally checked finite
return certificate.  The reverse implication uses only emptiness under
Collatz; the forward implication uses the explicit predecessor-density input
through the structurally merged FRONTIER_A receiver. -/
theorem COFINAL_SATURATED_BAD_UNCOVERED_HARMONIC_SMALL_27_IFF_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CofinalSaturatedBadUncoveredHarmonicSmall27 C ↔ CollatzConjecture := by
  constructor
  · intro hsmall
    let W : FrontierAUncoveredReturnExchangeWitness27 :=
      { certificate := C
        checked := hcheck
        supportSmall := hsmall }
    exact FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ W hPred
  · exact cofinalSaturatedBadUncoveredHarmonicSmall27_of_collatzConjecture C

end AttackOnCollatz
