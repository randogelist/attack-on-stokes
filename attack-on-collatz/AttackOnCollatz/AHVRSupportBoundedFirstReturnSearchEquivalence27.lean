import AttackOnCollatz.AHVRSupportBoundedFirstReturnSearch27

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnCollatz

/-!
# Exact equivalence for the bounded modulo-27 search

The bounded-search module proves that cofinal deterministic search success
implies Collatz.  This module supplies the converse.  Under Collatz, every
finite section input has a positive finite hitting time for `1`.  Summing these
finitely many hitting times gives one uniform search budget at each cutoff.
The direct-hit candidate at the chosen time is present in the deterministic
candidate list, so the search returns some accepted outcome.
-/

/-- Positive time indices are exactly the positive naturals bounded by the
search budget. -/
theorem mem_positiveSectionSearchSteps27 {budget steps : ℕ} :
    steps ∈ positiveSectionSearchSteps27 budget ↔
      0 < steps ∧ steps ≤ budget := by
  unfold positiveSectionSearchSteps27
  constructor
  · intro hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    have hjlt : j < budget := List.mem_range.mp hj
    omega
  · rintro ⟨hpos, hle⟩
    cases steps with
    | zero => omega
    | succ j =>
        apply List.mem_map.mpr
        refine ⟨j, List.mem_range.mpr ?_, rfl⟩
        omega

/-- Every positive direct-hit time below the budget occurs in the deterministic
candidate list. -/
theorem reachesOne_mem_rawSectionOutcomeCandidates27
    (C : DefectLexReturnCertificate27)
    {budget steps : ℕ} (hpos : 0 < steps) (hle : steps ≤ budget) :
    (RawSectionOutcome27.reachesOne steps : RawSectionOutcome27 C) ∈
      rawSectionOutcomeCandidates27 C budget := by
  unfold rawSectionOutcomeCandidates27
  apply List.mem_append.mpr
  left
  apply List.mem_map.mpr
  exact ⟨steps,
    mem_positiveSectionSearchSteps27.mpr ⟨hpos, hle⟩, rfl⟩

/-- If one candidate in a finite search list passes the checker, the
first-success search returns an accepted outcome. -/
theorem firstCheckedSectionOutcome27_exists_of_mem_checked
    {C : DefectLexReturnCertificate27} {n : ℕ}
    {candidates : List (RawSectionOutcome27 C)}
    {candidate : RawSectionOutcome27 C}
    (hmem : candidate ∈ candidates)
    (hchecked : candidate.check n = true) :
    ∃ outcome : RawSectionOutcome27 C,
      firstCheckedSectionOutcome27 n candidates = some outcome := by
  induction candidates generalizing candidate with
  | nil =>
      simp at hmem
  | cons head tail ih =>
      cases hhead : head.check n with
      | false =>
          simp only [List.mem_cons] at hmem
          rcases hmem with hEq | htail
          · subst candidate
            simp [hhead] at hchecked
          · obtain ⟨outcome, houtcome⟩ := ih htail hchecked
            exact ⟨outcome, by
              simp [firstCheckedSectionOutcome27, hhead, houtcome]⟩
      | true =>
          exact ⟨head, by
            simp [firstCheckedSectionOutcome27, hhead]⟩

/-- A verified direct path to `1` within the budget forces the bounded search
to return some accepted outcome. -/
theorem boundedSectionOutcomeSearch27_exists_of_reachesOne
    (C : DefectLexReturnCertificate27)
    {budget n steps : ℕ}
    (hpos : 0 < steps) (hle : steps ≤ budget)
    (hhit : iterate steps n = 1) :
    ∃ outcome : RawSectionOutcome27 C,
      boundedSectionOutcomeSearch27 C budget n = some outcome := by
  unfold boundedSectionOutcomeSearch27
  apply firstCheckedSectionOutcome27_exists_of_mem_checked
    (candidate :=
      (RawSectionOutcome27.reachesOne steps : RawSectionOutcome27 C))
  · exact reachesOne_mem_rawSectionOutcomeCandidates27 C hpos hle
  · simp [RawSectionOutcome27.check, hpos, hhit]

/-- Totalized chosen Collatz hitting time.  Only positive section inputs are
used below. -/
noncomputable def collatzSectionReachSteps27
    (hCollatz : CollatzConjecture) (n : ℕ) : ℕ :=
  if hn : 0 < n then collatzReachSteps27 hCollatz n hn else 0

/-- On a positive input the totalized time agrees with the original chosen
Collatz hitting time. -/
theorem collatzSectionReachSteps27_eq
    (hCollatz : CollatzConjecture) {n : ℕ} (hn : 0 < n) :
    collatzSectionReachSteps27 hCollatz n =
      collatzReachSteps27 hCollatz n hn := by
  simp [collatzSectionReachSteps27, hn]

/-- One uniform finite search budget at cutoff `X`.  The sum is deliberately
used instead of a maximum so that every individual chosen hitting time is
bounded by a standard nonnegative-summand argument. -/
noncomputable def collatzSectionSearchBudget27
    (hCollatz : CollatzConjecture) (X : ℕ) : ℕ :=
  ∑ n in sectionInputs27 X, collatzSectionReachSteps27 hCollatz n

/-- Every chosen hitting time in the finite section set is bounded by the
uniform cutoff budget. -/
theorem collatzReachSteps27_le_sectionSearchBudget
    (hCollatz : CollatzConjecture) {X : ℕ}
    (i : ↥(sectionInputs27 X)) :
    collatzReachSteps27 hCollatz i.1 (sectionInput27_pos i) ≤
      collatzSectionSearchBudget27 hCollatz X := by
  rw [← collatzSectionReachSteps27_eq hCollatz (sectionInput27_pos i)]
  unfold collatzSectionSearchBudget27
  exact Finset.single_le_sum
    (fun n _ => Nat.zero_le (collatzSectionReachSteps27 hCollatz n)) i.2

/-- Under Collatz the deterministic bounded search returns an accepted outcome
for each section input at the uniform cutoff budget. -/
theorem boundedSectionOutcomeSearch27_exists_of_collatz
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) {X : ℕ}
    (i : ↥(sectionInputs27 X)) :
    ∃ outcome : RawSectionOutcome27 C,
      boundedSectionOutcomeSearch27 C
        (collatzSectionSearchBudget27 hCollatz X) i.1 = some outcome := by
  let steps := collatzReachSteps27 hCollatz i.1 (sectionInput27_pos i)
  have hpos : 0 < steps := by
    dsimp [steps]
    exact collatzReachSteps27_pos hCollatz
      (sectionInput27_pos i) (sectionInput27_section i)
  have hle : steps ≤ collatzSectionSearchBudget27 hCollatz X := by
    dsimp [steps]
    exact collatzReachSteps27_le_sectionSearchBudget hCollatz i
  have hhit : iterate steps i.1 = 1 := by
    dsimp [steps]
    exact iterate_collatzReachSteps27 hCollatz i.1 (sectionInput27_pos i)
  exact boundedSectionOutcomeSearch27_exists_of_reachesOne
    C hpos hle hhit

/-- The selected deterministic search result for one finite section input. -/
noncomputable def collatzBoundedSectionOutcome27
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) {X : ℕ}
    (i : ↥(sectionInputs27 X)) : RawSectionOutcome27 C :=
  Classical.choose
    (boundedSectionOutcomeSearch27_exists_of_collatz C hCollatz i)

/-- Specification of the selected deterministic search result. -/
theorem collatzBoundedSectionOutcome27_spec
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) {X : ℕ}
    (i : ↥(sectionInputs27 X)) :
    boundedSectionOutcomeSearch27 C
        (collatzSectionSearchBudget27 hCollatz X) i.1 =
      some (collatzBoundedSectionOutcome27 C hCollatz i) :=
  Classical.choose_spec
    (boundedSectionOutcomeSearch27_exists_of_collatz C hCollatz i)

/-- Collatz constructs a successful deterministic bounded search at every
finite source cutoff. -/
noncomputable def successfulBoundedSectionOutcomeSearch27OfCollatz
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) (X : ℕ) :
    SuccessfulBoundedSectionOutcomeSearch27 C X where
  budget := collatzSectionSearchBudget27 hCollatz X
  batch :=
    { outcome := fun i => collatzBoundedSectionOutcome27 C hCollatz i }
  found := by
    intro i
    exact collatzBoundedSectionOutcome27_spec C hCollatz i

/-- Collatz therefore gives cofinal success of the fixed deterministic bounded
search.  In fact the search succeeds at every cutoff. -/
theorem cofinalSuccessfulBoundedSectionOutcomeSearch27_of_collatz
    (C : DefectLexReturnCertificate27)
    (hCollatz : CollatzConjecture) :
    CofinalSuccessfulBoundedSectionOutcomeSearch27 C := by
  intro X₀
  exact ⟨X₀, le_rfl,
    ⟨successfulBoundedSectionOutcomeSearch27OfCollatz C hCollatz X₀⟩⟩

/-- Exact root-map equivalence for the fixed deterministic bounded search. -/
theorem collatzConjecture_iff_cofinalSuccessfulBoundedSectionOutcomeSearch27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    CollatzConjecture ↔ CofinalSuccessfulBoundedSectionOutcomeSearch27 C := by
  constructor
  · exact cofinalSuccessfulBoundedSectionOutcomeSearch27_of_collatz C
  · exact COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27_IMPLIES_COLLATZ C hcheck

/-- The deterministic search and arbitrary accepted-batch front doors have the
same logical content once the finite edge table passes its checker. -/
theorem cofinalSuccessfulBoundedSearch27_iff_cofinalCheckedSectionBatches27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    CofinalSuccessfulBoundedSectionOutcomeSearch27 C ↔
      CofinalCheckedSectionOutcomeBatches27 C :=
  (collatzConjecture_iff_cofinalSuccessfulBoundedSectionOutcomeSearch27
    C hcheck).symm.trans
      (collatzConjecture_iff_cofinalCheckedSectionOutcomeBatches27 C hcheck)

/-- Published ordinary-map form of the exact deterministic-search equivalence. -/
theorem publishedOrdinaryCollatz_iff_cofinalSuccessfulBoundedSearch27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    PublishedOrdinaryCollatz ↔
      CofinalSuccessfulBoundedSectionOutcomeSearch27 C :=
  collatzConjecture_iff_publishedOrdinaryCollatz.symm.trans
    (collatzConjecture_iff_cofinalSuccessfulBoundedSectionOutcomeSearch27
      C hcheck)

/-- AHVR-facing exact bounded-search front door. -/
theorem AHVRPNT_COLLATZ_IFF_COFINAL_BOUNDED_FIRST_RETURN_SEARCH_27
    (C : DefectLexReturnCertificate27)
    (hcheck : C.check = true) :
    PublishedOrdinaryCollatz ↔
      CofinalSuccessfulBoundedSectionOutcomeSearch27 C :=
  publishedOrdinaryCollatz_iff_cofinalSuccessfulBoundedSearch27 C hcheck

end AttackOnCollatz
