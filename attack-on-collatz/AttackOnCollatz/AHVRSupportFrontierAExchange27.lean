import AttackOnCollatz.DefectLexCertificate27
import AttackOnCollatz.LocalFirstReturn27
import AttackOnCollatz.TwoModNineCapture
import ActualRestartProfile

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Structural merge of the modulo-27 return certificate with FRONTIER_A

This module constructs one common harmonic support envelope and proves directly
that its cofinal smallness gives the frozen `ActualFrontier` statement.  It
deliberately imports only the modulo-27 certificate/capture kernel and the
actual restart profile; no AHVR/Langlands aggregate module is in its import tree.
-/

/-! ## Ordinary/shortcut bridge, internal to the structural module -/

private theorem frontierAIter_add (a b n : ℕ) :
    CollatzBrutalChain.iterate CollatzBrutalChain.C (a + b) n =
      CollatzBrutalChain.iterate CollatzBrutalChain.C b
        (CollatzBrutalChain.iterate CollatzBrutalChain.C a n) := by
  induction a generalizing n with
  | zero => simp [CollatzBrutalChain.iterate]
  | succ a ih =>
      simpa only [Nat.succ_add, CollatzBrutalChain.iterate] using
        ih (CollatzBrutalChain.C n)

private theorem frontierAOrdinary_step_simulates_shortcut (n : ℕ) :
    ∃ t : ℕ,
      CollatzBrutalChain.iterate CollatzBrutalChain.C t n = step n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by
      simp [CollatzBrutalChain.iterate, CollatzBrutalChain.C, step, h]⟩
  · have heven : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by
      simp [CollatzBrutalChain.iterate, CollatzBrutalChain.C, step, h, heven]⟩

private theorem frontierAOrdinary_simulates_shortcutIter (k n : ℕ) :
    ∃ t : ℕ,
      CollatzBrutalChain.iterate CollatzBrutalChain.C t n = iterate k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := frontierAOrdinary_step_simulates_shortcut n
      obtain ⟨b, hb⟩ := ih (step n)
      refine ⟨a + b, ?_⟩
      rw [frontierAIter_add, ha]
      simpa [iterate] using hb

private theorem shortcutIter_reaches_odd_of_frontierAIter
    {n a k : ℕ} (haodd : a % 2 = 1)
    (h : CollatzBrutalChain.iterate CollatzBrutalChain.C k n = a) :
    ∃ j : ℕ, iterate j n = a := by
  induction k generalizing n with
  | zero =>
      exact ⟨0, by
        simpa [CollatzBrutalChain.iterate, iterate] using h⟩
  | succ k ih =>
      change CollatzBrutalChain.iterate CollatzBrutalChain.C k
          (CollatzBrutalChain.C n) = a at h
      obtain ⟨j, hj⟩ := ih h
      by_cases hn : n % 2 = 0
      · refine ⟨j + 1, ?_⟩
        change iterate j (step n) = a
        have hs : step n = CollatzBrutalChain.C n := by
          simp [step, CollatzBrutalChain.C, hn]
        rw [hs]
        exact hj
      · have heven : (3 * n + 1) % 2 = 0 := by omega
        have hstepOrd : step (CollatzBrutalChain.C n) = step n := by
          simp [CollatzBrutalChain.C, step, hn, heven]
        cases j with
        | zero =>
            have heq : CollatzBrutalChain.C n = a := by
              simpa [iterate] using hj
            have hOrdEven : CollatzBrutalChain.C n % 2 = 0 := by
              simp [CollatzBrutalChain.C, hn, heven]
            rw [heq] at hOrdEven
            omega
        | succ j =>
            refine ⟨j + 1, ?_⟩
            change iterate j (step n) = a
            have hj' : iterate j (step (CollatzBrutalChain.C n)) = a := by
              simpa [iterate] using hj
            rw [hstepOrd] at hj'
            exact hj'

/-- The ordinary reachability predicate in FRONTIER_A agrees pointwise with
root shortcut reachability. -/
theorem frontierAGood_iff_rootReachesOne (n : ℕ) :
    CollatzHypothesisDischarge.Good n ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact shortcutIter_reaches_odd_of_frontierAIter
      (by norm_num : (1 : ℕ) % 2 = 1) hk
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := frontierAOrdinary_simulates_shortcutIter k n
    exact ⟨t, ht.trans hk⟩

/-- The actual bad predicate used by FRONTIER_A is the root package's positive
nonconvergence predicate. -/
theorem frontierABad_iff_rootBad (n : ℕ) :
    CollatzHypothesisDischarge.Bad n ↔ 0 < n ∧ ¬ ReachesOne n := by
  unfold CollatzHypothesisDischarge.Bad
  rw [frontierAGood_iff_rootReachesOne]

/-- The complete ordinary and shortcut Collatz statements agree. -/
theorem frontierACollatz_iff_rootCollatzConjecture :
    CollatzBrutalChain.Collatz ↔ CollatzConjecture := by
  constructor
  · intro h n hn
    exact (frontierAGood_iff_rootReachesOne n).1 (h n hn)
  · intro h n hn
    exact (frontierAGood_iff_rootReachesOne n).2 (h n hn)

private theorem reachesOne_step_of_reachesOne {n : ℕ}
    (h : ReachesOne n) : ReachesOne (step n) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
      have hn : n = 1 := by simpa [iterate] using hk
      subst n
      exact ⟨1, by norm_num [iterate, step]⟩
  | succ k =>
      exact ⟨k, by simpa [iterate] using hk⟩

private theorem reachesOne_iterate_of_reachesOne (j : ℕ) {n : ℕ}
    (h : ReachesOne n) : ReachesOne (iterate j n) := by
  induction j generalizing n with
  | zero => simpa [iterate] using h
  | succ j ih =>
      simpa [iterate] using ih (reachesOne_step_of_reachesOne h)

/-! ## Concrete certificate order -/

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
  | succ t ih => simpa [iterate, step] using ih

/-- Concrete phase/depth pair attached to an integer. -/
def defectLexMeasure27
    (C : DefectLexReturnCertificate27) (n : ℕ) : ℕ × ℕ :=
  (C.phaseRank (C.stateOf n), C.depth n)

/-- Pullback of lexicographic natural order along the certificate measure. -/
def DefectLexOrder27 (C : DefectLexReturnCertificate27)
    (m n : ℕ) : Prop :=
  Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
    (defectLexMeasure27 C m) (defectLexMeasure27 C n)

/-- The certificate order is well-founded. -/
theorem wellFounded_defectLexOrder27
    (C : DefectLexReturnCertificate27) :
    WellFounded (DefectLexOrder27 C) := by
  have hlex : WellFounded
      (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)) :=
    wellFounded_lt.prod_lex wellFounded_lt
  unfold DefectLexOrder27
  exact WellFounded.onFun hlex

/-- A locally checked compatible edge strictly lowers the concrete measure. -/
theorem defectLexMeasure27_lt_of_checkedEdge
    {C : DefectLexReturnCertificate27}
    (hcheck : C.check = true)
    {m n : ℕ} {edge : DefectLexReturnEdge27 C.stateCount}
    (hedge : edge ∈ C.edges)
    (hcompatible : C.EdgeCompatible edge m n) :
    DefectLexOrder27 C m n := by
  have hedgeCheck : C.checkEdge edge = true :=
    defectLexCheckEdges_sound C C.edges hcheck edge hedge
  unfold DefectLexReturnCertificate27.EdgeCompatible at hcompatible
  rcases hcompatible with ⟨hm, hn, hdynamic⟩
  unfold DefectLexReturnCertificate27.checkEdge at hedgeCheck
  unfold DefectLexOrder27 defectLexMeasure27
  cases hkind : edge.kind with
  | phase =>
      simp only [hkind] at hedgeCheck hdynamic
      apply Prod.lex_def.mpr
      left
      have hphase := of_decide_eq_true hedgeCheck
      simpa [hm, hn] using hphase
  | depth =>
      simp only [hkind, Bool.and_eq_true] at hedgeCheck hdynamic
      apply Prod.lex_def.mpr
      right
      constructor
      · have hphase := of_decide_eq_true hedgeCheck.1
        simpa [hm, hn] using hphase
      · unfold DefectLexReturnCertificate27.depth
        exact padicValNat_two_lt_of_dyadic_transport
          (of_decide_eq_true hedgeCheck.2.1)
          (of_decide_eq_true hedgeCheck.2.2)
          hdynamic.1 hdynamic.2.1 hdynamic.2.2

/-- A bad section point eventually encounters a bad uncovered first return. -/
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

/-- Every positive bad start reaches the saturated support. -/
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

/-- Saturation membership implies positive nonconvergence of the source. -/
theorem rootBad_of_badUncoveredSaturation27
    (C : DefectLexReturnCertificate27)
    {n : ℕ} (hsaturation : BadUncoveredSaturation27 C n) :
    0 < n ∧ ¬ ReachesOne n := by
  rcases hsaturation with ⟨j, a, hja, haBad, haUncovered⟩
  rcases haUncovered with ⟨m, hreturn, _huncovered⟩
  have hnPos : 0 < n := by
    by_contra hn
    have hnZero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    rw [iterate_zero_root] at hja
    have haPos : 0 < a :=
      FrontierSuper.twentyModTwentySeven_pos hreturn.1
    omega
  refine ⟨hnPos, ?_⟩
  intro hnReach
  have htail : ReachesOne (iterate j n) :=
    reachesOne_iterate_of_reachesOne j hnReach
  rw [hja] at htail
  exact haBad htail

/-- The saturated bad-uncovered support is exactly the actual bad set. -/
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

/-! ## Native FRONTIER_A common-support witness -/

/-- One common support envelope, independent of the restart-layer index. -/
def frontierAUncoveredEnvelope27
    (C : DefectLexReturnCertificate27) (N _k : ℕ) : ℝ :=
  DaggerMazur.density (BadUncoveredSaturation27 C) (N + 1)

/-- The common envelope is the actual bad harmonic mass. -/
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
theorem frontierAUncoveredEnvelope27_layerMajorant
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) (N k : ℕ) :
    CollatzActualProfile.layerMass N k ≤ frontierAUncoveredEnvelope27 C N k := by
  rw [frontierAUncoveredEnvelope27_eq_actualBadMass C hcheck N k]
  exact CollatzActualProfile.LAYER_MASS_LE_BAD N k

/-- Cofinal epsilon-smallness of the one common saturated-support envelope. -/
def CofinalSaturatedBadUncoveredHarmonicSmall27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    DaggerMazur.density (BadUncoveredSaturation27 C) (N + 1) < ε

/-- Structurally merged witness: finite return data plus one common support
smallness statement. -/
structure FrontierAUncoveredReturnExchangeWitness27 where
  certificate : DefectLexReturnCertificate27
  checked : certificate.check = true
  supportSmall :
    CofinalSaturatedBadUncoveredHarmonicSmall27 certificate

namespace FrontierAUncoveredReturnExchangeWitness27

/-- The structurally merged witness establishes the frozen actual restart
frontier directly, at one common cutoff for all active failure layers. -/
theorem actualFrontier
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    CollatzActualProfile.ActualFrontier := by
  intro ε hε N₀
  obtain ⟨N, hN, hsmall⟩ := W.supportSmall ε hε N₀
  refine ⟨N, hN, ?_⟩
  have hmax := CollatzActualProfile.LAYER_MAX_LE_BAD N
  rw [← frontierAUncoveredEnvelope27_eq_actualBadMass
      W.certificate W.checked N 0] at hmax
  exact lt_of_le_of_lt hmax hsmall

/-- Any separately established FRONTIER_A-to-ordinary-Collatz closure consumes
the same structural witness without changing its support or cutoff. -/
theorem collatzConjecture_of_frontierClosure
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hClosure :
      CollatzActualProfile.ActualFrontier → CollatzBrutalChain.Collatz) :
    CollatzConjecture :=
  frontierACollatz_iff_rootCollatzConjecture.mp (hClosure W.actualFrontier)

end FrontierAUncoveredReturnExchangeWitness27

/-- Public structural-merge endpoint. -/
theorem FRONTIER_A_STRUCTURAL_MERGE_OF_UNCOVERED_RETURN_EXCHANGE_27
    (W : FrontierAUncoveredReturnExchangeWitness27) :
    CollatzActualProfile.ActualFrontier :=
  W.actualFrontier

/-- Explicit receiving endpoint for the independently established Mazur/direct
basin closure from FRONTIER_A to ordinary Collatz. -/
theorem FRONTIER_A_UNCOVERED_RETURN_EXCHANGE_27_IMPLIES_COLLATZ_OF_CLOSURE
    (W : FrontierAUncoveredReturnExchangeWitness27)
    (hClosure :
      CollatzActualProfile.ActualFrontier → CollatzBrutalChain.Collatz) :
    CollatzConjecture :=
  W.collatzConjecture_of_frontierClosure hClosure

end AttackOnCollatz
