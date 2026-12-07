import AttackOnCollatz.AHVRSupportFirstReturnCoverageDefect27
import ZeroDensityClosure

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Structural merge of the modulo-27 return certificate with FRONTIER_A

This module does not append the return-certificate criterion after
`CollatzActualProfile.ActualFrontier`.  It constructs the actual
`CollatzZeroDensityATier.FrontierMajorantCertificate` consumed by FRONTIER_A.

For a locally checked defect table `C`, let `BadUncoveredSaturation27 C` be the
set of starts whose shortcut orbit reaches a bad source of an uncovered first
return.  Well-founded descent along covered edges proves that this support is
exactly the actual Collatz bad set.  Its normalized harmonic mass is therefore
one common, `k`-independent majorant for every actual restart-failure layer.
-/

/-- The ordinary iterator used by the frozen FRONTIER_A package agrees with the
ordinary iterator already used by the AHVR/Mazur branch. -/
theorem frontierAIter_eq_publishedOrdinaryIter (k n : ℕ) :
    CollatzBrutalChain.iterate CollatzBrutalChain.C k n =
      publishedOrdinaryIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      change CollatzBrutalChain.iterate CollatzBrutalChain.C k
          (CollatzBrutalChain.C n) =
        publishedOrdinaryIter k (publishedOrdinaryStep n)
      rw [show CollatzBrutalChain.C n = publishedOrdinaryStep n by rfl]
      exact ih (publishedOrdinaryStep n)

/-- Pointwise agreement of ordinary reachability predicates. -/
theorem frontierAGood_iff_publishedOrdinaryReachesOne (n : ℕ) :
    CollatzHypothesisDischarge.Good n ↔ PublishedOrdinaryReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← frontierAIter_eq_publishedOrdinaryIter]
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [frontierAIter_eq_publishedOrdinaryIter]
    exact hk

/-- The actual bad predicate used by FRONTIER_A is the root package's positive
nonconvergence predicate. -/
theorem frontierABad_iff_rootBad (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔
      0 < n ∧ ¬ ReachesOne n := by
  constructor
  · rintro ⟨hn, hnotGood⟩
    refine ⟨hn, ?_⟩
    intro hReach
    have hShortcut : ∃ t : ℕ, iterate t n = 1 := by
      simpa [ReachesOne] using hReach
    have hOrdinary : PublishedOrdinaryReachesOne n :=
      (publishedOrdinaryReachesOne_iff_shortcutReachability n).2 hShortcut
    exact hnotGood
      ((frontierAGood_iff_publishedOrdinaryReachesOne n).2 hOrdinary)
  · rintro ⟨hn, hnotReach⟩
    refine ⟨hn, ?_⟩
    intro hGood
    have hOrdinary : PublishedOrdinaryReachesOne n :=
      (frontierAGood_iff_publishedOrdinaryReachesOne n).1 hGood
    have hShortcut : ∃ t : ℕ, iterate t n = 1 :=
      (publishedOrdinaryReachesOne_iff_shortcutReachability n).1 hOrdinary
    exact hnotReach (by simpa [ReachesOne] using hShortcut)

/-- The full ordinary Collatz statements of the two packages agree. -/
theorem frontierACollatz_iff_publishedOrdinaryCollatz :
    CollatzBrutalChain.Collatz ↔ PublishedOrdinaryCollatz := by
  constructor
  · intro h n hn
    exact (frontierAGood_iff_publishedOrdinaryReachesOne n).1 (h n hn)
  · intro h n hn
    exact (frontierAGood_iff_publishedOrdinaryReachesOne n).2 (h n hn)

/-- A section source whose genuine first return is represented by no listed
certificate edge. -/
def UncoveredFirstReturnSource27
    (C : DefectLexReturnCertificate27) (n : ℕ) : Prop :=
  ∃ m : ℕ, FirstReturn27 m n ∧
    ∀ edge : DefectLexReturnEdge27 C.stateCount,
      edge ∈ C.edges → ¬ C.EdgeCompatible edge m n

/-- An uncovered first-return source which itself does not reach one. -/
def BadUncoveredFirstReturnSource27
    (C : DefectLexReturnCertificate27) (n : ℕ) : Prop :=
  ¬ ReachesOne n ∧ UncoveredFirstReturnSource27 C n

/-- Full predecessor saturation of the bad uncovered-return support. -/
def BadUncoveredSaturation27
    (C : DefectLexReturnCertificate27) (n : ℕ) : Prop :=
  ∃ t a : ℕ, iterate t n = a ∧ BadUncoveredFirstReturnSource27 C a

private theorem iterate_zero_root (t : ℕ) : iterate t 0 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simpa [iterate, step] using ih

/-- A bad point already in the selected section eventually encounters a bad
uncovered first return.  If its first return is covered, the checked edge
strictly lowers the certificate's well-founded lexicographic measure. -/
theorem badSection_mem_badUncoveredSaturation27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    ∀ n : ℕ, TwentyModTwentySeven n → ¬ ReachesOne n →
      BadUncoveredSaturation27 C n := by
  intro n
  let P : ℕ → Prop := fun x =>
    TwentyModTwentySeven x → ¬ ReachesOne x →
      BadUncoveredSaturation27 C x
  change P n
  refine WellFounded.induction (wellFounded_defectLexOrder27 C) n ?_
  intro n ih hsection hbad
  obtain ⟨m, hreturn⟩ := firstReturn27_of_bad_section hsection hbad
  by_cases hcovered :
      ∃ edge : DefectLexReturnEdge27 C.stateCount,
        edge ∈ C.edges ∧ C.EdgeCompatible edge m n
  · obtain ⟨edge, hedge, hcompatible⟩ := hcovered
    have hlt : DefectLexOrder27 C m n :=
      defectLexMeasure27_lt_of_checkedEdge hcheck hedge hcompatible
    have hmBad : ¬ ReachesOne m := by
      intro hmReach
      exact hbad (reachesOne_of_firstReturn27 hreturn hmReach)
    obtain ⟨j, a, hja, ha⟩ := ih m hlt hreturn.2.1 hmBad
    rcases hreturn with
      ⟨_hsource, _htarget, steps, _hsteps, hhit, _hfirst⟩
    refine ⟨steps + j, a, ?_, ha⟩
    rw [iterate_add_constructive27]
    have hrootHit : iterate steps n = m :=
      (iterate_eq_frontier steps n).trans hhit
    rw [hrootHit]
    exact hja
  · refine ⟨0, n, rfl, hbad, ?_⟩
    refine ⟨m, hreturn, ?_⟩
    intro edge hedge hcompatible
    exact hcovered ⟨edge, hedge, hcompatible⟩

/-- Every positive bad start reaches the saturated bad-uncovered support. -/
theorem rootBad_mem_badUncoveredSaturation27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    {n : ℕ} (hn : 0 < n) (hbad : ¬ ReachesOne n) :
    BadUncoveredSaturation27 C n := by
  have hbadFrontier : FrontierSuper.Bad n := by
    intro hreach
    exact hbad ((reachesOne_iff_frontier n).2 hreach)
  obtain ⟨k, hsectionFrontier⟩ :=
    badOrbitHitsTwentyModTwentySeven_unconditional n hn hbadFrontier
  have hsection : TwentyModTwentySeven (iterate k n) := by
    rw [iterate_eq_frontier]
    exact hsectionFrontier
  have htargetBad : ¬ ReachesOne (iterate k n) := by
    intro htargetReach
    exact hbad (reachesOne_of_iterate_reachesOne n k htargetReach)
  obtain ⟨j, a, hja, ha⟩ :=
    badSection_mem_badUncoveredSaturation27 C hcheck
      (iterate k n) hsection htargetBad
  refine ⟨k + j, a, ?_, ha⟩
  rw [iterate_add_constructive27]
  exact hja

/-- Membership in the saturated bad-uncovered support implies positive
nonconvergence of the original start. -/
theorem rootBad_of_badUncoveredSaturation27
    (C : DefectLexReturnCertificate27)
    {n : ℕ} (hsaturation : BadUncoveredSaturation27 C n) :
    0 < n ∧ ¬ ReachesOne n := by
  rcases hsaturation with ⟨j, a, hja, haBad, haUncovered⟩
  rcases haUncovered with ⟨m, hreturn, _huncovered⟩
  have haPos : 0 < a :=
    FrontierSuper.twentyModTwentySeven_pos hreturn.1
  have hnPos : 0 < n := by
    by_contra hn
    have hnZero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rw [iterate_zero_root] at hja
    omega
  refine ⟨hnPos, ?_⟩
  intro hnReach
  have htail : ∃ k : ℕ, iterate k (iterate j n) = 1 :=
    iterate_tail_reaches_one hnReach j
  rw [hja] at htail
  exact haBad htail

/-- Structural support identity: for every locally checked finite edge table,
its saturated bad-uncovered support is exactly the actual bad set used by
FRONTIER_A. -/
theorem frontierABad_iff_badUncoveredSaturation27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ BadUncoveredSaturation27 C n := by
  constructor
  · intro hbad
    have hroot := (frontierABad_iff_rootBad n).1 hbad
    exact rootBad_mem_badUncoveredSaturation27 C hcheck hroot.1 hroot.2
  · intro hsaturation
    exact (frontierABad_iff_rootBad n).2
      (rootBad_of_badUncoveredSaturation27 C hsaturation)

/-- One common support envelope, independent of the restart-layer index. -/
def frontierAUncoveredEnvelope27
    (C : DefectLexReturnCertificate27) (N _k : ℕ) : ℝ :=
  DaggerMazur.density (BadUncoveredSaturation27 C) (N + 1)

/-- The common support envelope is definitionally the actual bad harmonic mass
once the local edge table has passed its checker. -/
theorem frontierAUncoveredEnvelope27_eq_actualBadMass
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) (N k : ℕ) :
    frontierAUncoveredEnvelope27 C N k =
      CollatzHypothesisDischarge.actualBadMass N := by
  have hpred :
      BadUncoveredSaturation27 C = CollatzHypothesisDischarge.Bad := by
    funext n
    exact propext
      (frontierABad_iff_badUncoveredSaturation27 C hcheck n).symm
  unfold frontierAUncoveredEnvelope27
  rw [hpred]
  rfl

/-- The saturated support envelope dominates every actual failure layer. -/
theorem frontierAUncoveredEnvelope27_actualLayerMajorant
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    CollatzHardFrontier.ActualLayerMajorant
      (frontierAUncoveredEnvelope27 C) := by
  intro N k hk
  rw [frontierAUncoveredEnvelope27_eq_actualBadMass C hcheck N k]
  exact CollatzActualProfile.LAYER_MASS_LE_BAD N k

/-- Cofinal dyadic smallness of the one common saturated-support envelope. -/
def CofinalSaturatedBadUncoveredHarmonicSmall27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    DaggerMazur.density (BadUncoveredSaturation27 C) (N + 1) ≤
      (1 / 2 : ℝ) ^ q

/-- The support-smallness statement is exactly a FRONTIER_A dyadic-majorant
provider for the rank-one envelope. -/
theorem frontierAUncoveredEnvelope27_cofinalDyadicMajorant
    (C : DefectLexReturnCertificate27)
    (hsmall : CofinalSaturatedBadUncoveredHarmonicSmall27 C) :
    CollatzHardFrontier.CofinalDyadicMajorant
      (frontierAUncoveredEnvelope27 C) := by
  intro q N₀
  obtain ⟨N, hN, hsmallN⟩ := hsmall q N₀
  refine ⟨N, hN, ?_⟩
  intro k hk
  simpa [frontierAUncoveredEnvelope27] using hsmallN

/-- Structurally merged witness: finite return data plus one common support
smallness statement. -/
structure FrontierAUncoveredReturnExchangeWitness27 where
  certificate : DefectLexReturnCertificate27
  checked : certificate.check = true
  supportSmall :
    CofinalSaturatedBadUncoveredHarmonicSmall27 certificate

namespace FrontierAUncoveredReturnExchangeWitness27

/-- The exact majorant certificate expected by the frozen FRONTIER_A package. -/
def toFrontierMajorantCertificate
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    CollatzZeroDensityATier.FrontierMajorantCertificate where
  U := frontierAUncoveredEnvelope27 W.certificate
  sound :=
    frontierAUncoveredEnvelope27_actualLayerMajorant
      W.certificate W.checked
  cofinalSmall :=
    frontierAUncoveredEnvelope27_cofinalDyadicMajorant
      W.certificate W.supportSmall

/-- The structurally merged support witness establishes the actual restart
frontier itself, not merely a downstream implication from it. -/
theorem actualFrontier
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    CollatzActualProfile.ActualFrontier :=
  CollatzZeroDensityATier.FRONTIER_MAJORANT_CERTIFICATE_IMPLIES_ACTUAL_FRONTIER
    W.toFrontierMajorantCertificate

/-- Explicit-premise Collatz closure, without consuming the literature axiom
bundled in the frozen zero-density package. -/
theorem publishedOrdinaryCollatz_of_predecessorDensity
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    PublishedOrdinaryCollatz := by
  apply frontierACollatz_iff_publishedOrdinaryCollatz.mp
  exact CollatzDirectBasin.ACTUAL_FRONTIER_PREDECESSOR_CLOSURE
    W.actualFrontier hPred

/-- Root shortcut-map form of the explicit-premise closure. -/
theorem collatzConjecture_of_predecessorDensity
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzConjecture :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mpr
    (W.publishedOrdinaryCollatz_of_predecessorDensity hPred)

/-- Literature-bound wrapper.  Its only nonstandard dependency is the explicit
Mazur predecessor-density declaration already isolated by the frozen
FRONTIER_A zero-density package. -/
theorem publishedOrdinaryCollatz_of_mazurLiterature
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    PublishedOrdinaryCollatz := by
  apply frontierACollatz_iff_publishedOrdinaryCollatz.mp
  exact CollatzZeroDensityATier.MAZUR_FRONTIER_MAJORANT_ZERO_DENSITY_IMPLIES_COLLATZ
    W.toFrontierMajorantCertificate

end FrontierAUncoveredReturnExchangeWitness27

/-- Public structural-merge endpoint. -/
theorem FRONTIER_A_STRUCTURAL_MERGE_OF_UNCOVERED_RETURN_EXCHANGE_27
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    CollatzActualProfile.ActualFrontier :=
  W.actualFrontier

/-- Explicit Mazur-premise endpoint from the same structurally merged object. -/
theorem FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hPred : CollatzHypothesisDischarge.ActualPredecessorDensity) :
    CollatzConjecture :=
  W.collatzConjecture_of_predecessorDensity hPred

end AttackOnCollatz
