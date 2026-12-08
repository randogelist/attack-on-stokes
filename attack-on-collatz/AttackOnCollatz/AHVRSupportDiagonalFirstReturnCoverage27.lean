import AttackOnCollatz.AHVRSupportExecutableFirstReturnCoverage27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Single-scale executable first-return coverage

The executable coverage checker has two cutoffs: a source cutoff `X` and a time
cutoff `H`.  Every actual first return has finite source and time coordinates,
so it is enough to check diagonal squares `(N,N)` at arbitrarily large scales.
This produces a one-parameter certification target suitable for a sequential
finite computation.
-/

/-- Every diagonal source/time square passes the finite Boolean checker. -/
def AllDiagonalFirstReturnCoverageChecks27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ N : ℕ, boundedFirstReturnCoverageCheck27 C N N = true

/-- Diagonal finite coverage checks succeed at arbitrarily large scales. -/
def CofinalDiagonalFirstReturnCoverageChecks27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧
      boundedFirstReturnCoverageCheck27 C N N = true

/-- Global first-return coverage supplies every diagonal finite check. -/
theorem allDiagonalFirstReturnCoverageChecks27_of_covers
    (C : DefectLexReturnCertificate27)
    (hcoverage : C.CoversFirstReturns) :
    AllDiagonalFirstReturnCoverageChecks27 C := by
  intro N
  exact all_boundedFirstReturnCoverageChecks27_of_covers
    C hcoverage N N

/-- Successful checks on every diagonal square recover global coverage. -/
theorem coversFirstReturns_of_allDiagonalCoverageChecks27
    (C : DefectLexReturnCertificate27)
    (hdiagonal : AllDiagonalFirstReturnCoverageChecks27 C) :
    C.CoversFirstReturns := by
  intro m n hreturn
  rcases hreturn with
    ⟨hsource, htarget, steps, hpos, hhit, hfirst⟩
  let N := max n steps
  have hnN : n ≤ N := by
    dsimp [N]
    exact Nat.le_max_left n steps
  have hstepsN : steps ≤ N := by
    dsimp [N]
    exact Nat.le_max_right n steps
  have hnpos : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsource
  have hnmem : n ∈ sectionInputs27 N := by
    unfold sectionInputs27
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hnpos, hnN⟩, hsource⟩
  have htime : FirstReturnAtTime27 steps n := by
    refine ⟨hpos, hsource, ?_, hfirst⟩
    simpa [hhit] using htarget
  have hbounded : BoundedFirstReturnCoverage27 C N N :=
    boundedFirstReturnCoverageCheck27_sound (hdiagonal N)
  obtain ⟨edge, hedge, hcompatible⟩ :=
    hbounded n hnmem steps hstepsN htime
  refine ⟨edge, hedge, ?_⟩
  simpa [hhit] using hcompatible

/-- Exact all-diagonal form of global first-return coverage. -/
theorem coversFirstReturns_iff_allDiagonalCoverageChecks27
    (C : DefectLexReturnCertificate27) :
    C.CoversFirstReturns ↔
      AllDiagonalFirstReturnCoverageChecks27 C :=
  ⟨allDiagonalFirstReturnCoverageChecks27_of_covers C,
    coversFirstReturns_of_allDiagonalCoverageChecks27 C⟩

/-- Global coverage supplies cofinally many successful diagonal checks. -/
theorem cofinalDiagonalFirstReturnCoverageChecks27_of_covers
    (C : DefectLexReturnCertificate27)
    (hcoverage : C.CoversFirstReturns) :
    CofinalDiagonalFirstReturnCoverageChecks27 C := by
  intro N₀
  exact ⟨N₀, le_rfl,
    allDiagonalFirstReturnCoverageChecks27_of_covers C hcoverage N₀⟩

/-- Cofinal diagonal checks recover every finite first return. -/
theorem coversFirstReturns_of_cofinalDiagonalCoverageChecks27
    (C : DefectLexReturnCertificate27)
    (hdiagonal : CofinalDiagonalFirstReturnCoverageChecks27 C) :
    C.CoversFirstReturns := by
  intro m n hreturn
  rcases hreturn with
    ⟨hsource, htarget, steps, hpos, hhit, hfirst⟩
  obtain ⟨N, hmaxN, hcheck⟩ := hdiagonal (max n steps)
  have hnN : n ≤ N :=
    (Nat.le_max_left n steps).trans hmaxN
  have hstepsN : steps ≤ N :=
    (Nat.le_max_right n steps).trans hmaxN
  have hnpos : 0 < n := FrontierSuper.twentyModTwentySeven_pos hsource
  have hnmem : n ∈ sectionInputs27 N := by
    unfold sectionInputs27
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨hnpos, hnN⟩, hsource⟩
  have htime : FirstReturnAtTime27 steps n := by
    refine ⟨hpos, hsource, ?_, hfirst⟩
    simpa [hhit] using htarget
  have hbounded : BoundedFirstReturnCoverage27 C N N :=
    boundedFirstReturnCoverageCheck27_sound hcheck
  obtain ⟨edge, hedge, hcompatible⟩ :=
    hbounded n hnmem steps hstepsN htime
  refine ⟨edge, hedge, ?_⟩
  simpa [hhit] using hcompatible

/-- Exact one-parameter cofinal form of the global coverage obligation. -/
theorem coversFirstReturns_iff_cofinalDiagonalCoverageChecks27
    (C : DefectLexReturnCertificate27) :
    C.CoversFirstReturns ↔
      CofinalDiagonalFirstReturnCoverageChecks27 C :=
  ⟨cofinalDiagonalFirstReturnCoverageChecks27_of_covers C,
    coversFirstReturns_of_cofinalDiagonalCoverageChecks27 C⟩

/-- The diagonal and rectangular cofinal finite-check interfaces have exactly
the same logical content. -/
theorem cofinalDiagonalCoverageChecks27_iff_cofinalRectangularChecks27
    (C : DefectLexReturnCertificate27) :
    CofinalDiagonalFirstReturnCoverageChecks27 C ↔
      CofinalBoundedFirstReturnCoverageChecks27 C :=
  (coversFirstReturns_iff_cofinalDiagonalCoverageChecks27 C).symm.trans
    (coversFirstReturns_iff_cofinalBoundedCoverageChecks27 C)

/-- Root shortcut-Collatz closure from one finite edge table and a cofinal
sequence of successful diagonal coverage checks. -/
theorem COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalDiagonalFirstReturnCoverageChecks27 C) :
    CollatzConjecture :=
  DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ_UNCONDITIONALLY
    C ⟨hedges,
      coversFirstReturns_of_cofinalDiagonalCoverageChecks27 C hcoverage⟩

/-- Published ordinary-map form of the diagonal finite-check closure. -/
theorem COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_PUBLISHED_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalDiagonalFirstReturnCoverageChecks27 C) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

/-- AHVR-facing prime-support consequence of the one-parameter coverage
certificate. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_COFINAL_DIAGONAL_COVERAGE_27
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalDiagonalFirstReturnCoverageChecks27 C) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

/-- The diagonal coverage certificate also yields the compatible finite prime
certificate tower. -/
theorem nonempty_nestedPrimeBatches_of_cofinalDiagonalCoverage27
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hcoverage : CofinalDiagonalFirstReturnCoverageChecks27 C) :
    Nonempty NestedCheckedRawPrimeCoalescenceBatches :=
  nonempty_nestedBatches_of_collatzConjecture
    (COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
      C hedges hcoverage)

end AttackOnCollatz
