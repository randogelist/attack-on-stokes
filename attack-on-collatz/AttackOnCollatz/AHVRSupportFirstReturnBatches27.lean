import AttackOnCollatz.AHVRSupportTwentySevenBridge
import AttackOnCollatz.LocalFirstReturn27

set_option autoImplicit false

namespace AttackOnCollatz

/-!
# Executable cofinal first-return batches on `20 mod 27`

A finite batch assigns every section input below a cutoff one of two finite
certificates:

* a direct finite path to `1`; or
* a first positive return together with an index into a checked
  `DefectLexReturnCertificate27` edge table.

The batch checker is executable. A cofinal family of accepted batches is enough
to cover every section input and close Collatz by well-founded induction on the
certificate's phase/defect measure. This avoids retaining the global
`CoversFirstReturns` proposition as a primitive input.
-/

/-- Boolean verification that no positive time below `steps` returns to the
selected section. -/
def noEarlierTwentySevenReturnCheck (steps n : ℕ) : Bool :=
  (List.range steps).all fun j =>
    decide (j = 0 ∨
      ¬ TwentyModTwentySeven
        (FrontierSuper.iter FrontierSuper.shortcut j n))

/-- Soundness of the bounded no-earlier-return checker. -/
theorem noEarlierTwentySevenReturnCheck_sound {steps n : ℕ}
    (hcheck : noEarlierTwentySevenReturnCheck steps n = true) :
    ∀ j : ℕ, 0 < j → j < steps →
      ¬ TwentyModTwentySeven
        (FrontierSuper.iter FrontierSuper.shortcut j n) := by
  intro j hjpos hjlt
  have hall :
      ∀ x ∈ List.range steps,
        decide (x = 0 ∨
          ¬ TwentyModTwentySeven
            (FrontierSuper.iter FrontierSuper.shortcut x n)) = true := by
    simpa [noEarlierTwentySevenReturnCheck, List.all_eq_true] using hcheck
  have hjmem : j ∈ List.range steps := by
    simpa using hjlt
  have hor :
      j = 0 ∨
        ¬ TwentyModTwentySeven
          (FrontierSuper.iter FrontierSuper.shortcut j n) :=
    of_decide_eq_true (hall j hjmem)
  exact hor.resolve_left (Nat.ne_of_gt hjpos)

/-- Finite data attached to one section input. The edge index is intrinsically
bounded by the certificate's finite edge list. -/
inductive RawSectionOutcome27 (C : DefectLexReturnCertificate27) where
  | reachesOne (steps : ℕ)
  | firstReturn (steps : ℕ) (edgeIndex : Fin C.edges.length)

/-- Semantic result recovered from one accepted raw section outcome. -/
inductive CheckedSectionOutcome27
    (C : DefectLexReturnCertificate27) (n : ℕ) : Type where
  | reachesOne (hreach : ReachesOne n)
  | firstReturn
      (m : ℕ)
      (edge : DefectLexReturnEdge27 C.stateCount)
      (hreturn : FirstReturn27 m n)
      (edge_mem : edge ∈ C.edges)
      (compatible : C.EdgeCompatible edge m n)

namespace RawSectionOutcome27

/-- Executable checker for one section outcome. -/
def check {C : DefectLexReturnCertificate27} (n : ℕ) :
    RawSectionOutcome27 C → Bool
  | .reachesOne steps =>
      decide (0 < steps) && decide (iterate steps n = 1)
  | .firstReturn steps edgeIndex =>
      decide (0 < steps) &&
      decide (TwentyModTwentySeven n) &&
      decide (TwentyModTwentySeven
        (FrontierSuper.iter FrontierSuper.shortcut steps n)) &&
      noEarlierTwentySevenReturnCheck steps n &&
      decide (C.EdgeCompatible (C.edges.get edgeIndex)
        (FrontierSuper.iter FrontierSuper.shortcut steps n) n)

/-- Every accepted raw outcome yields either an actual path to one or one
checked first-return edge. -/
theorem check_sound {C : DefectLexReturnCertificate27} {n : ℕ}
    {outcome : RawSectionOutcome27 C}
    (hchecked : outcome.check n = true) :
    CheckedSectionOutcome27 C n := by
  cases outcome with
  | reachesOne steps =>
      simp only [check, Bool.and_eq_true] at hchecked
      exact CheckedSectionOutcome27.reachesOne
        ⟨steps, of_decide_eq_true hchecked.2⟩
  | firstReturn steps edgeIndex =>
      simp only [check, Bool.and_eq_true] at hchecked
      rcases hchecked with
        ⟨hpos, hsource, htarget, hfirst, hcompatible⟩
      let m := FrontierSuper.iter FrontierSuper.shortcut steps n
      have hmSection : TwentyModTwentySeven m := by
        apply of_decide_eq_true
        simpa [m] using htarget
      have hret : FirstReturn27 m n := by
        refine ⟨of_decide_eq_true hsource, hmSection, steps,
          of_decide_eq_true hpos, rfl, ?_⟩
        exact noEarlierTwentySevenReturnCheck_sound hfirst
      have hcomp : C.EdgeCompatible (C.edges.get edgeIndex) m n := by
        apply of_decide_eq_true
        simpa [m] using hcompatible
      exact CheckedSectionOutcome27.firstReturn
        m (C.edges.get edgeIndex) hret
        (List.get_mem C.edges edgeIndex) hcomp

end RawSectionOutcome27

/-- Section inputs covered at one finite cutoff. -/
def sectionInputs27 (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter TwentyModTwentySeven

/-- One finite outcome table for all section inputs at most `X`. -/
structure RawSectionOutcomeBatch27
    (C : DefectLexReturnCertificate27) (X : ℕ) where
  outcome : ↥(sectionInputs27 X) → RawSectionOutcome27 C

namespace RawSectionOutcomeBatch27

/-- One Boolean check for the entire finite section batch. -/
def check {C : DefectLexReturnCertificate27} {X : ℕ}
    (batch : RawSectionOutcomeBatch27 C X) : Bool :=
  (sectionInputs27 X).attach.toList.all fun i =>
    (batch.outcome i).check i.1

/-- Soundness of an accepted finite section batch. -/
theorem check_sound {C : DefectLexReturnCertificate27} {X : ℕ}
    (batch : RawSectionOutcomeBatch27 C X)
    (hchecked : batch.check = true)
    (i : ↥(sectionInputs27 X)) :
    CheckedSectionOutcome27 C i.1 := by
  have hall :
      ∀ x ∈ (sectionInputs27 X).attach.toList,
        (batch.outcome x).check x.1 = true := by
    simpa [check, List.all_eq_true] using hchecked
  apply RawSectionOutcome27.check_sound
  exact hall i (by simp)

end RawSectionOutcomeBatch27

/-- One accepted finite section batch above a prescribed source cutoff. -/
structure CheckedSectionOutcomeBatchAbove27
    (C : DefectLexReturnCertificate27) (X₀ : ℕ) where
  cutoff : ℕ
  cutoff_ge : X₀ ≤ cutoff
  batch : RawSectionOutcomeBatch27 C cutoff
  checked : batch.check = true

/-- Accepted section batches exist at arbitrarily large cutoffs. -/
def CofinalCheckedSectionOutcomeBatches27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ X₀ : ℕ, Nonempty (CheckedSectionOutcomeBatchAbove27 C X₀)

/-- A cofinal accepted family supplies one checked outcome for every section
input. -/
theorem checkedSectionOutcome_of_cofinal
    {C : DefectLexReturnCertificate27}
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C)
    {n : ℕ} (hnpos : 0 < n) (hsection : TwentyModTwentySeven n) :
    CheckedSectionOutcome27 C n := by
  classical
  let witness : CheckedSectionOutcomeBatchAbove27 C n :=
    Classical.choice (hcofinal n)
  have hnmem : n ∈ sectionInputs27 witness.cutoff := by
    unfold sectionInputs27
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, witness.cutoff_ge⟩, hsection⟩
  let i : ↥(sectionInputs27 witness.cutoff) := ⟨n, hnmem⟩
  have hout := witness.batch.check_sound witness.checked i
  simpa [i] using hout

/-- Lexicographic measure induced by a finite defect certificate. -/
def defectLexMeasure27 (C : DefectLexReturnCertificate27) (n : ℕ) :
    ℕ × ℕ :=
  (C.phaseRank (C.stateOf n), C.depth n)

/-- Pullback of lexicographic natural order along the certificate measure. -/
def DefectLexOrder27 (C : DefectLexReturnCertificate27)
    (m n : ℕ) : Prop :=
  Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)
    (defectLexMeasure27 C m) (defectLexMeasure27 C n)

/-- The certificate measure induces a well-founded relation on inputs. -/
theorem wellFounded_defectLexOrder27
    (C : DefectLexReturnCertificate27) :
    WellFounded (DefectLexOrder27 C) := by
  have hlex : WellFounded
      (Prod.Lex (fun a b : ℕ => a < b) (fun a b : ℕ => a < b)) :=
    wellFounded_lt.prod_lex wellFounded_lt
  exact WellFounded.onFun hlex (defectLexMeasure27 C)

/-- One listed edge whose finite checker succeeds strictly decreases the
certificate measure. -/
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

/-- Cofinal accepted finite section batches prove convergence of every point in
the selected section. -/
theorem section_reachesOne_of_cofinal_checkedSectionBatches27
    {C : DefectLexReturnCertificate27}
    (hcheck : C.check = true)
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C) :
    ∀ n : ℕ, TwentyModTwentySeven n → ReachesOne n := by
  intro n
  let P : ℕ → Prop := fun x => TwentyModTwentySeven x → ReachesOne x
  change P n
  refine WellFounded.induction (wellFounded_defectLexOrder27 C) n ?_
  intro n ih
  change TwentyModTwentySeven n → ReachesOne n
  intro hsection
  have hnpos : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsection
  have hout := checkedSectionOutcome_of_cofinal hcofinal hnpos hsection
  cases hout with
  | reachesOne hreach =>
      exact hreach
  | firstReturn m edge hreturn hedge hcompatible =>
      have hlt : DefectLexOrder27 C m n :=
        defectLexMeasure27_lt_of_checkedEdge hcheck hedge hcompatible
      have hmReach : ReachesOne m := (ih m hlt) hreturn.2.1
      exact reachesOne_of_firstReturn27 hreturn hmReach

/-- The executable finite-batch front door. Unconditional modulo-9/27 capture
plus a checked certificate and cofinal accepted section batches imply root
shortcut Collatz. -/
theorem COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C) :
    CollatzConjecture := by
  intro n hn
  by_contra hbad
  have hbadFrontier : FrontierSuper.Bad n := by
    intro hreach
    exact hbad ((reachesOne_iff_frontier n).2 hreach)
  obtain ⟨k, hsectionFrontier⟩ :=
    badOrbitHitsTwentyModTwentySeven_unconditional n hn hbadFrontier
  have hsectionRoot : TwentyModTwentySeven (iterate k n) := by
    rw [iterate_eq_frontier]
    exact hsectionFrontier
  have htarget : ReachesOne (iterate k n) :=
    section_reachesOne_of_cofinal_checkedSectionBatches27
      hcheck hcofinal (iterate k n) hsectionRoot
  exact hbad (reachesOne_of_iterate_reachesOne n k htarget)

/-- Published ordinary-map form of the executable section-batch closure. -/
theorem COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_PUBLISHED_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
      C hcheck hcofinal)

/-- AHVR-facing prime-support consequence of the executable section batches. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_COFINAL_CHECKED_SECTION_BATCHES_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
      C hcheck hcofinal)

/-- The same finite section batches generate a restriction-compatible tower of
checked finite prime-coalescence certificates. -/
theorem nonempty_nestedPrimeBatches_of_cofinal_checkedSectionBatches27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hcofinal : CofinalCheckedSectionOutcomeBatches27 C) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
      C hcheck hcofinal)

end AttackOnCollatz
