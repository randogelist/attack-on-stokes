import AttackOnCollatz.AHVRSupportFirstReturnBatchEquivalence27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Bounded executable search for modulo-27 first-return certificates

The preceding finite-batch layer accepts externally supplied raw outcomes. This
module fixes an explicit finite candidate list and an explicit deterministic
search. At step budget `H`, the search tries

* every direct path length `1, ..., H`; then
* every pair consisting of a return length `1, ..., H` and an edge of the
  finite `DefectLexReturnCertificate27` table.

A successful result is accepted only through the existing Boolean outcome
checker. Therefore the search itself is untrusted data processing; its soundness
is inherited from the checker.
-/

/-- Return the first candidate accepted by the existing outcome checker. -/
def firstCheckedSectionOutcome27
    {C : DefectLexReturnCertificate27} (n : ℕ) :
    List (RawSectionOutcome27 C) → Option (RawSectionOutcome27 C)
  | [] => none
  | outcome :: outcomes =>
      match outcome.check n with
      | true => some outcome
      | false => firstCheckedSectionOutcome27 n outcomes

/-- Any result returned by the deterministic list search passes the outcome
checker. -/
theorem firstCheckedSectionOutcome27_sound
    {C : DefectLexReturnCertificate27} {n : ℕ}
    {candidates : List (RawSectionOutcome27 C)}
    {outcome : RawSectionOutcome27 C}
    (hfound : firstCheckedSectionOutcome27 n candidates = some outcome) :
    outcome.check n = true := by
  induction candidates with
  | nil =>
      simp [firstCheckedSectionOutcome27] at hfound
  | cons head tail ih =>
      cases hhead : head.check n with
      | false =>
          simp [firstCheckedSectionOutcome27, hhead] at hfound
          exact ih hfound
      | true =>
          simp [firstCheckedSectionOutcome27, hhead] at hfound
          subst outcome
          exact hhead

/-- Positive time indices `1, ..., budget`. -/
def positiveSectionSearchSteps27 (budget : ℕ) : List ℕ :=
  (List.range budget).map Nat.succ

/-- The complete finite candidate list inspected at one step budget. Direct
paths to one are tried before first-return edges. -/
def rawSectionOutcomeCandidates27
    (C : DefectLexReturnCertificate27) (budget : ℕ) :
    List (RawSectionOutcome27 C) :=
  let steps := positiveSectionSearchSteps27 budget
  steps.map
      (fun t =>
        (RawSectionOutcome27.reachesOne t : RawSectionOutcome27 C)) ++
    steps.flatMap
      (fun t =>
        (List.finRange C.edges.length).map
          (fun edgeIndex =>
            (RawSectionOutcome27.firstReturn t edgeIndex :
              RawSectionOutcome27 C)))

/-- Deterministic bounded search for one section input. -/
def boundedSectionOutcomeSearch27
    (C : DefectLexReturnCertificate27) (budget n : ℕ) :
    Option (RawSectionOutcome27 C) :=
  firstCheckedSectionOutcome27 n
    (rawSectionOutcomeCandidates27 C budget)

/-- Every bounded-search result passes the existing executable checker. -/
theorem boundedSectionOutcomeSearch27_sound
    {C : DefectLexReturnCertificate27} {budget n : ℕ}
    {outcome : RawSectionOutcome27 C}
    (hfound : boundedSectionOutcomeSearch27 C budget n = some outcome) :
    outcome.check n = true :=
  firstCheckedSectionOutcome27_sound hfound

/-- A successful search at cutoff `X` uses one uniform finite step budget and
records the actual deterministic result for every section input below `X`. -/
structure SuccessfulBoundedSectionOutcomeSearch27
    (C : DefectLexReturnCertificate27) (X : ℕ) where
  budget : ℕ
  batch : RawSectionOutcomeBatch27 C X
  found :
    ∀ i : ↥(sectionInputs27 X),
      boundedSectionOutcomeSearch27 C budget i.1 =
        some (batch.outcome i)

namespace SuccessfulBoundedSectionOutcomeSearch27

/-- A successful deterministic search produces an accepted finite raw batch. -/
theorem batch_check
    {C : DefectLexReturnCertificate27} {X : ℕ}
    (search : SuccessfulBoundedSectionOutcomeSearch27 C X) :
    search.batch.check = true := by
  unfold RawSectionOutcomeBatch27.check
  apply List.all_eq_true.mpr
  intro i hi
  exact boundedSectionOutcomeSearch27_sound (search.found i)

end SuccessfulBoundedSectionOutcomeSearch27

/-- The explicit bounded search succeeds at arbitrarily large source cutoffs.
The step budget may grow with the cutoff. -/
def CofinalSuccessfulBoundedSectionOutcomeSearch27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ X₀ : ℕ,
    ∃ X : ℕ, X₀ ≤ X ∧
      Nonempty (SuccessfulBoundedSectionOutcomeSearch27 C X)

/-- Cofinal deterministic-search success supplies the earlier cofinal accepted
batch interface. -/
theorem cofinalCheckedSectionOutcomeBatches27_of_boundedSearch
    {C : DefectLexReturnCertificate27}
    (hsearch : CofinalSuccessfulBoundedSectionOutcomeSearch27 C) :
    CofinalCheckedSectionOutcomeBatches27 C := by
  intro X₀
  obtain ⟨X, hX, ⟨search⟩⟩ := hsearch X₀
  exact ⟨{
    cutoff := X
    cutoff_ge := hX
    batch := search.batch
    checked := search.batch_check
  }⟩

/-- Concrete search front door for the root shortcut Collatz statement. -/
theorem COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hsearch : CofinalSuccessfulBoundedSectionOutcomeSearch27 C) :
    CollatzConjecture :=
  COFINAL_CHECKED_DEFECT_LEX_SECTION_BATCHES_27_IMPLIES_COLLATZ
    C hcheck
      (cofinalCheckedSectionOutcomeBatches27_of_boundedSearch hsearch)

/-- Published ordinary-map form of the bounded-search closure. -/
theorem COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_PUBLISHED_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hsearch : CofinalSuccessfulBoundedSectionOutcomeSearch27 C) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ
      C hcheck hsearch)

/-- AHVR-facing prime-support consequence of the explicit bounded search. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hsearch : CofinalSuccessfulBoundedSectionOutcomeSearch27 C) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ
      C hcheck hsearch)

/-- The bounded search also produces the compatible finite prime-certificate
tower used by the AHVR support branch. -/
theorem nonempty_nestedPrimeBatches_of_cofinal_boundedFirstReturnSearch27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true)
    (hsearch : CofinalSuccessfulBoundedSectionOutcomeSearch27 C) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ
      C hcheck hsearch)

end AttackOnCollatz
