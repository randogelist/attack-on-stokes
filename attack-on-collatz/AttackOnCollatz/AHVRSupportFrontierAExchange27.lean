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

/-- The concrete phase/depth pair attached to one integer by a finite defect
certificate. -/
def defectLexMeasure27
    (C : DefectLexReturnCertificate27) (n : ℕ) : ℕ × ℕ :=
  (C.phaseRank (C.stateOf n), C.depth n)

/-- Pull back lexicographic natural-number descent along the concrete
certificate measure. -/
def DefectLexOrder27
    (C : DefectLexReturnCertificate27) : ℕ → ℕ → Prop :=
  InvImage
    (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b))
    (defectLexMeasure27 C)

/-- The concrete certificate order is well-founded independently of whether
all first returns are covered. -/
theorem wellFounded_defectLexOrder27
    (C : DefectLexReturnCertificate27) :
    WellFounded (DefectLexOrder27 C) := by
  unfold DefectLexOrder27
  exact InvImage.wf (defectLexMeasure27 C)
    (wellFounded_lt.prod_lex wellFounded_lt)

/-- Every locally checked compatible edge strictly lowers the concrete
lexicographic phase/two-adic-depth measure. -/
theorem defectLexMeasure27_lt_of_checkedEdge
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    {edge : DefectLexReturnEdge27 C.stateCount}
    (hedge : edge ∈ C.edges)
    {m n : ℕ}
    (hcompatible : C.EdgeCompatible edge m n) :
    DefectLexOrder27 C m n := by
  unfold DefectLexOrder27 defectLexMeasure27
  unfold DefectLexReturnCertificate27.EdgeCompatible at hcompatible
  rcases hcompatible with ⟨hm, hn, hdynamic⟩
  have hedgeCheck : C.checkEdge edge = true :=
    defectLexCheckEdges_sound C C.edges hcheck edge hedge
  unfold DefectLexReturnCertificate27.checkEdge at hedgeCheck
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
    h