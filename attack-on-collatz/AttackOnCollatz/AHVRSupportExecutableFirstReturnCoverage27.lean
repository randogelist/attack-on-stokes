import AttackOnCollatz.AHVRSupportBoundedFirstReturnSearchEquivalence27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Executable bounded coverage of modulo-27 first returns

`DefectLexReturnCertificate27.CoversFirstReturns` is the substantive global
coverage premise in the finite defect/valuation route.  This module replaces
that unbounded proposition by a cofinal family of finite Boolean checks.

For a source cutoff `X` and time cutoff `H`, the checker enumerates every
section input `n <= X` and every positive time `t <= H`.  Whenever `t` is the
first positive return time of `n` to `20 mod 27`, it verifies that at least one
edge of the finite defect certificate is dynamically compatible with that
return.  Direct paths to `1` are not part of this checker, so this is a genuine
first-return coverage interface rather than another restatement of Collatz.
-/

/-- Semantic statement that `steps` is the first positive return time of `n`
to the selected modulo-27 section. -/
def FirstReturnAtTime27 (steps n : ℕ) : Prop :=
  0 < steps ∧
  TwentyModTwentySeven n ∧
  TwentyModTwentySeven
    (FrontierSuper.iter FrontierSuper.shortcut steps n) ∧
  ∀ j : ℕ, 0 < j → j < steps →
    ¬ TwentyModTwentySeven
      (FrontierSuper.iter FrontierSuper.shortcut j n)

/-- The bounded no-earlier-return checker is complete as well as sound. -/
theorem noEarlierTwentySevenReturnCheck_complete {steps n : ℕ}
    (hfirst :
      ∀ j : ℕ, 0 < j → j < steps →
        ¬ TwentyModTwentySeven
          (FrontierSuper.iter FrontierSuper.shortcut j n)) :
    noEarlierTwentySevenReturnCheck steps n = true := by
  unfold noEarlierTwentySevenReturnCheck
  apply List.all_eq_true.mpr
  intro j hjmem
  have hjlt : j < steps := List.mem_range.mp hjmem
  apply decide_eq_true
  by_cases hjzero : j = 0
  · exact Or.inl hjzero
  · exact Or.inr (hfirst j (by omega) hjlt)

/-- Executable recognition of one first-return time. -/
def firstReturnAtTimeCheck27 (steps n : ℕ) : Bool :=
  decide (0 < steps) &&
  decide (TwentyModTwentySeven n) &&
  decide (TwentyModTwentySeven
    (FrontierSuper.iter FrontierSuper.shortcut steps n)) &&
  noEarlierTwentySevenReturnCheck steps n

/-- Exact specification of the first-return-time checker. -/
theorem firstReturnAtTimeCheck27_eq_true_iff (steps n : ℕ) :
    firstReturnAtTimeCheck27 steps n = true ↔
      FirstReturnAtTime27 steps n := by
  constructor
  · intro hcheck
    simp only [firstReturnAtTimeCheck27, Bool.and_eq_true] at hcheck
    rcases hcheck with ⟨hpos, hsource, htarget, hfirst⟩
    exact ⟨of_decide_eq_true hpos,
      of_decide_eq_true hsource,
      of_decide_eq_true htarget,
      noEarlierTwentySevenReturnCheck_sound hfirst⟩
  · rintro ⟨hpos, hsource, htarget, hfirst⟩
    simp only [firstReturnAtTimeCheck27, Bool.and_eq_true]
    exact ⟨decide_eq_true hpos,
      decide_eq_true hsource,
      decide_eq_true htarget,
      noEarlierTwentySevenReturnCheck_complete hfirst⟩

/-- A recognized first-return time gives the canonical target/source
`FirstReturn27` witness. -/
theorem FirstReturnAtTime27.toFirstReturn27
    {steps n : ℕ} (h : FirstReturnAtTime27 steps n) :
    FirstReturn27
      (FrontierSuper.iter FrontierSuper.shortcut steps n) n := by
  rcases h with ⟨hpos, hsource, htarget, hfirst⟩
  exact ⟨hsource, htarget, steps, hpos, rfl, hfirst⟩

/-- Recursive executable search for a compatible edge inside a finite edge
list. -/
def compatibleEdgesCheck27
    (C : DefectLexReturnCertificate27) (m n : ℕ) :
    List (DefectLexReturnEdge27 C.stateCount) → Bool
  | [] => false
  | edge :: edges =>
      decide (C.EdgeCompatible edge m n) ||
        compatibleEdgesCheck27 C m n edges

/-- Soundness of the finite compatible-edge search. -/
theorem compatibleEdgesCheck27_sound
    (C : DefectLexReturnCertificate27) (m n : ℕ) :
    ∀ edges : List (DefectLexReturnEdge27 C.stateCount),
      compatibleEdgesCheck27 C m n edges = true →
      ∃ edge ∈ edges, C.EdgeCompatible edge m n := by
  intro edges
  induction edges with
  | nil =>
      intro hcheck
      simp [compatibleEdgesCheck27] at hcheck
  | cons head tail ih =>
      intro hcheck
      simp only [compatibleEdgesCheck27, Bool.or_eq_true] at hcheck
      rcases hcheck with hhead | htail
      · exact ⟨head, by simp, of_decide_eq_true hhead⟩
      · obtain ⟨edge, hedge, hcompatible⟩ := ih htail
        exact ⟨edge, by simp [hedge], hcompatible⟩

/-- Completeness of the finite compatible-edge search. -/
theorem compatibleEdgesCheck27_complete
    (C : DefectLexReturnCertificate27) (m n : ℕ) :
    ∀ edges : List (DefectLexReturnEdge27 C.stateCount),
      (∃ edge ∈ edges, C.EdgeCompatible edge m n) →
      compatibleEdgesCheck27 C m n edges = true := by
  intro edges
  induction edges with
  | nil =>
      rintro ⟨edge, hedge, _⟩
      simp at hedge
  | cons head tail ih =>
      rintro ⟨edge, hedge, hcompatible⟩
      simp only [List.mem_cons] at hedge
      simp only [compatibleEdgesCheck27, Bool.or_eq_true]
      rcases hedge with rfl | hedge
      · exact Or.inl (decide_eq_true hcompatible)
      · exact Or.inr (ih ⟨edge, hedge, hcompatible⟩)

/-- Boolean statement that some listed certificate edge covers the proposed
return. -/
def compatibleEdgeCheck27
    (C : DefectLexReturnCertificate27) (m n : ℕ) : Bool :=
  compatibleEdgesCheck27 C m n C.edges

/-- Exact specification of the finite compatible-edge checker. -/
theorem compatibleEdgeCheck27_eq_true_iff
    (C : DefectLexReturnCertificate27) (m n : ℕ) :
    compatibleEdgeCheck27 C m n = true ↔
      ∃ edge ∈ C.edges, C.EdgeCompatible edge m n := by
  constructor
  · exact compatibleEdgesCheck27_sound C m n C.edges
  · exact compatibleEdgesCheck27_complete C m n C.edges

/-- One coverage cell: if `(steps,n)` is a genuine first-return pair, require a
compatible listed edge; otherwise accept the cell. -/
def firstReturnCoverageCellCheck27
    (C : DefectLexReturnCertificate27) (steps n : ℕ) : Bool :=
  if firstReturnAtTimeCheck27 steps n = true then
    compatibleEdgeCheck27 C
      (FrontierSuper.iter FrontierSuper.shortcut steps n) n
  else
    true

/-- Semantic bounded coverage statement. -/
def BoundedFirstReturnCoverage27
    (C : DefectLexReturnCertificate27) (X H : ℕ) : Prop :=
  ∀ n : ℕ, n ∈ sectionInputs27 X →
    ∀ steps : ℕ, steps ≤ H → FirstReturnAtTime27 steps n →
      ∃ edge ∈ C.edges,
        C.EdgeCompatible edge
          (FrontierSuper.iter FrontierSuper.shortcut steps n) n

/-- One fully executable finite coverage check over the source/time rectangle
`n <= X`, `1 <= steps <= H`. -/
def boundedFirstReturnCoverageCheck27
    (C : DefectLexReturnCertificate27) (X H : ℕ) : Bool :=
  (sectionInputs27 X).toList.all fun n =>
    (positiveSectionSearchSteps27 H).all fun steps =>
      firstReturnCoverageCellCheck27 C steps n

/-- Soundness of one bounded finite coverage check. -/
theorem boundedFirstReturnCoverageCheck27_sound
    {C : DefectLexReturnCertificate27} {X H : ℕ}
    (hcheck : boundedFirstReturnCoverageCheck27 C X H = true) :
    BoundedFirstReturnCoverage27 C X H := by
  intro n hn steps hsteps hfirst
  have hallSources :
      ∀ x ∈ (sectionInputs27 X).toList,
        (positiveSectionSearchSteps27 H).all
          (fun t => firstReturnCoverageCellCheck27 C t x) = true := by
    simpa [boundedFirstReturnCoverageCheck27, List.all_eq_true] using hcheck
  have hnList : n ∈ (sectionInputs27 X).toList := by
    simpa using hn
  have hallSteps :
      ∀ t ∈ positiveSectionSearchSteps27 H,
        firstReturnCoverageCellCheck27 C t n = true := by
    simpa [List.all_eq_true] using hallSources n hnList
  have hstepsMem : steps ∈ positiveSectionSearchSteps27 H :=
    mem_positiveSectionSearchSteps27.mpr ⟨hfirst.1, hsteps⟩
  have hcell := hallSteps steps hstepsMem
  have hfirstCheck : firstReturnAtTimeCheck27 steps n = true :=
    (firstReturnAtTimeCheck27_eq_true_iff steps n).2 hfirst
  have hcompatibleCheck :
      compatibleEdgeCheck27 C
        (FrontierSuper.iter FrontierSuper.shortcut steps n) n = true := by
    simpa [firstReturnCoverageCellCheck27, hfirstCheck] using hcell
  exact (compatibleEdgeCheck27_eq_true_iff C
    (FrontierSuper.iter FrontierSuper.shortcut steps n) n).1
      hcompatibleCheck

/-- Completeness of one bounded finite coverage check. -/
theorem boundedFirstReturnCoverageCheck27_complete
    {C : DefectLexReturnCertificate27} {X H : ℕ}
    (hcoverage : BoundedFirstReturnCoverage27 C X H) :
    boundedFirstReturnCoverageCheck27 C X H = true := by
  unfold boundedFirstReturnCoverageCheck27
  apply List.all_eq_true.mpr
  intro n hnList
  have hn : n ∈ sectionInputs27 X := by
    simpa using hnList
  apply List.all_eq_true.mpr
  intro steps hstepsMem
  have hstepsData := mem_positiveSectionSearchSteps27.mp hstepsMem
  by_cases hfirstCheck : firstReturnAtTimeCheck27 steps n = true
  · have hfirst : FirstReturnAtTime27 steps n :=
      (firstReturnAtTimeCheck27_eq_true_iff steps n).1 hfirstCheck
    obtain ⟨edge, hedge, hcompatible⟩ :=
      hcoverage n hn steps hstepsData.2 hfirst
    have hcompatibleCheck :
        compatibleEdgeCheck27 C
          (FrontierSuper.iter FrontierSuper.shortcut steps n) n = true :=
      (compatibleEdgeCheck27_eq_true_iff C
        (FrontierSuper.iter FrontierSuper.shortcut steps n) n).2
          ⟨edge, hedge, hcompatible⟩
    simp [firstReturnCoverageCellCheck27,
      hfirstCheck, hcompatibleCheck]
  · simp [firstReturnCoverageCellCheck27, hfirstCheck]

/-- Exact finite-check specification at one bounded rectangle. -/
theorem boundedFirstReturnCoverageCheck27_eq_true_iff
    (C : DefectLexReturnCertificate27) (X H : ℕ) :
    boundedFirstReturnCoverageCheck27 C X H = true ↔
      BoundedFirstReturnCoverage27 C X H :=
  ⟨boundedFirstReturnCoverageCheck27_sound,
    boundedFirstReturnCoverageCheck27_complete⟩

/-- Global first-return coverage implies every finite Boolean coverage check. -/
theorem all_boundedFirstReturnCoverageChecks27_of_covers
    (C : DefectLexReturnCertificate27)
    (hcoverage : C.CoversFirstReturns) :
    ∀ X H : ℕ, boundedFirstReturnCoverageCheck27 C X H = true := by
  intro X H
  apply boundedFirstReturnCoverageCheck27_complete
  intro n hn steps hsteps hfirst
  exact hcoverage hfirst.toFirstReturn27

/-- Conversely, successful Boolean coverage checks on every bounded rectangle
recover the original global coverage proposition. -/
theorem coversFirstReturns_of_all_boundedCoverageChecks27
    (C : DefectLexReturnCertificate27)
    (hall : ∀ X H : ℕ,
      boundedFirstReturnCoverageCheck27 C X H = true) :
    C.CoversFirstReturns := by
  intro m n hreturn
  rcases hreturn with
    ⟨hsource, htarget, steps, hpos, hhit, hfirst⟩
  have hnpos : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsource
  have hnmem : n ∈ sectionInputs27 n := by
    unfold sectionInputs27
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hnpos, le_rfl⟩, hsource⟩
  have htime : FirstReturnAtTime27 steps n := by
    refine ⟨hpos, hsource, ?_, hfirst⟩
    simpa [hhit] using htarget
  have hbounded : BoundedFirstReturnCoverage27 C n steps :=
    boundedFirstReturnCoverageCheck27_sound (hall n steps)
  obtain ⟨edge, hedge, hcompatible⟩ :=
    hbounded n hnmem steps le_rfl htime
  refine ⟨edge, hedge, ?_⟩
  simpa [hhit] using hcompatible

/-- The original global coverage proposition is exactly the assertion that all
finite Boolean source/time rectangles pass. -/
theorem coversFirstReturns_iff_all_boundedCoverageChecks27
    (C : DefectLexReturnCertificate27) :
    C.CoversFirstReturns ↔
      ∀ X H : ℕ, boundedFirstReturnCoverageCheck27 C X H = true :=
  ⟨all_boundedFirstReturnCoverageChecks27_of_covers C,
    coversFirstReturns_of_all_boundedCoverageChecks27 C⟩

/-- It is enough for successful finite coverage rectangles to occur cofinally
in both source and time cutoffs. -/
def CofinalBoundedFirstReturnCoverageChecks27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ X₀ H₀ : ℕ,
    ∃ X H : ℕ,
      X₀ ≤ X ∧ H₀ ≤ H ∧
        boundedFirstReturnCoverageCheck27 C X H = true

/-- Global coverage supplies cofinal executable coverage checks. -/
theorem cofinalBoundedFirstReturnCoverageChecks27_of_covers
    (C : DefectLexReturnCertificate27)
    (hcoverage : C.CoversFirstReturns) :
    CofinalBoundedFirstReturnCoverageChecks27 C := by
  intro X₀ H₀
  exact ⟨X₀, H₀, le_rfl, le_rfl,
    all_boundedFirstReturnCoverageChecks27_of_covers C hcoverage X₀ H₀⟩

/-- Cofinal executable coverage checks recover global first-return coverage. -/
theorem coversFirstReturns_of_cofinalBoundedCoverageChecks27
    (C : DefectLexReturnCertificate27)
    (hcofinal : CofinalBoundedFirstReturnCoverageChecks27 C) :
    C.CoversFirstReturns := by
  intro m n hreturn
  rcases hreturn with
    ⟨hsource, htarget, steps, hpos, hhit, hfirst⟩
  obtain ⟨X, H, hnX, hstepsH, hcheck⟩ := hcofinal n steps
  have hnpos : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsource
  have hnmem : n ∈ sectionInputs27 X := by
    unfold sectionInputs27
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hnpos, hnX⟩, hsource⟩
  have htime : FirstReturnAtTime27 steps n := by
    refine ⟨hpos, hsource, ?_, hfirst⟩
    simpa [hhit] using htarget
  have hbounded : BoundedFirstReturnCoverage27 C X H :=
    boundedFirstReturnCoverageCheck27_sound hcheck
  obtain ⟨edge, hedge, hcompatible⟩ :=
    hbounded n hnmem steps hstepsH htime
  refine ⟨edge, hedge, ?_⟩
  simpa [hhit] using hcompatible

/-- Exact cofinal finite-check form of the substantive first-return coverage
obligation. -/
theorem coversFirstReturns_iff_cofinalBoundedCoverageChecks27
    (C : DefectLexReturnCertificate27) :
    C.CoversFirstReturns ↔
      CofinalBoundedFirstReturnCoverageChecks27 C :=
  ⟨cofinalBoundedFirstReturnCoverageChecks27_of_covers C,
    coversFirstReturns_of_cofinalBoundedCoverageChecks27 C⟩

/-- Root shortcut-Collatz closure from a checked finite edge table and cofinal
successful finite coverage checks. -/
theorem COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalBoundedFirstReturnCoverageChecks27 C) :
    CollatzConjecture :=
  DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    C ⟨hedges,
      coversFirstReturns_of_cofinalBoundedCoverageChecks27 C hcoverage⟩

/-- Published ordinary-map form of the executable first-return coverage
closure. -/
theorem COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_PUBLISHED_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalBoundedFirstReturnCoverageChecks27 C) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

/-- AHVR-facing prime-support consequence of cofinal executable first-return
coverage. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_COFINAL_EXECUTABLE_COVERAGE_27
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalBoundedFirstReturnCoverageChecks27 C) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

/-- The same executable coverage certificate generates the compatible finite
prime-certificate tower. -/
theorem nonempty_nestedPrimeBatches_of_cofinalExecutableCoverage27
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalBoundedFirstReturnCoverageChecks27 C) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (COFINAL_EXECUTABLE_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

end AttackOnCollatz
