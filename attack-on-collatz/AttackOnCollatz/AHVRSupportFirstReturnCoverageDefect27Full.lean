import AttackOnCollatz.AHVRSupportDiagonalFirstReturnCoverage27

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-!
# Monotone scalar defect for executable first-return coverage

The bounded first-return checker is downward closed in both cutoffs.  Hence a
failure at one diagonal scale persists at every larger scale.  This module
packages that obstruction as a monotone `0/1` defect and records an explicit
finite failure witness.

This is a non-tautological certificate interface: the checker contains only
first-return recognition and finite edge compatibility.  It does not accept a
direct path to `1` as a substitute for missing edge coverage.
-/

/-- The finite section-input sets are monotone in their cutoff. -/
theorem sectionInputs27_mono {X Y : ℕ} (hXY : X ≤ Y) :
    sectionInputs27 X ⊆ sectionInputs27 Y := by
  intro n hn
  unfold sectionInputs27 at hn ⊢
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hsection⟩
  rcases Finset.mem_Icc.mp hnIcc with ⟨hnOne, hnX⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hnOne, hnX.trans hXY⟩, hsection⟩

/-- Semantic bounded coverage is downward closed in both source and time
cutoffs. -/
theorem boundedFirstReturnCoverage27_mono
    (C : DefectLexReturnCertificate27)
    {X Y H K : ℕ} (hXY : X ≤ Y) (hHK : H ≤ K)
    (hcoverage : BoundedFirstReturnCoverage27 C Y K) :
    BoundedFirstReturnCoverage27 C X H := by
  intro n hn steps hsteps hfirst
  exact hcoverage n (sectionInputs27_mono hXY hn) steps
    (hsteps.trans hHK) hfirst

/-- The executable finite checker inherits the same downward monotonicity. -/
theorem boundedFirstReturnCoverageCheck27_mono
    (C : DefectLexReturnCertificate27)
    {X Y H K : ℕ} (hXY : X ≤ Y) (hHK : H ≤ K)
    (hcheck : boundedFirstReturnCoverageCheck27 C Y K = true) :
    boundedFirstReturnCoverageCheck27 C X H = true := by
  apply boundedFirstReturnCoverageCheck27_complete
  exact boundedFirstReturnCoverage27_mono C hXY hHK
    (boundedFirstReturnCoverageCheck27_sound hcheck)

/-- The diagonal checker used by the one-parameter coverage program. -/
def diagonalFirstReturnCoverageCheck27
    (C : DefectLexReturnCertificate27) (N : ℕ) : Bool :=
  boundedFirstReturnCoverageCheck27 C N N

/-- A successful larger diagonal square certifies every smaller square. -/
theorem diagonalFirstReturnCoverageCheck27_mono
    (C : DefectLexReturnCertificate27)
    {N M : ℕ} (hNM : N ≤ M)
    (hcheck : diagonalFirstReturnCoverageCheck27 C M = true) :
    diagonalFirstReturnCoverageCheck27 C N = true := by
  exact boundedFirstReturnCoverageCheck27_mono C hNM hNM hcheck

/-- Once a diagonal coverage failure appears, it persists at every larger
scale. -/
theorem diagonalFirstReturnCoverageCheck27_false_mono
    (C : DefectLexReturnCertificate27)
    {N M : ℕ} (hNM : N ≤ M)
    (hfail : diagonalFirstReturnCoverageCheck27 C N = false) :
    diagonalFirstReturnCoverageCheck27 C M = false := by
  cases hM : diagonalFirstReturnCoverageCheck27 C M with
  | false => exact hM
  | true =>
      have hNtrue : diagonalFirstReturnCoverageCheck27 C N = true :=
        diagonalFirstReturnCoverageCheck27_mono C hNM hM
      have hFalse : False := by
        simpa [hfail] using hNtrue
      exact hFalse.elim

/-- Finite data witnessing one uncovered first return inside a bounded
source/time rectangle. -/
structure FirstReturnCoverageFailureWitness27
    (C : DefectLexReturnCertificate27) (X H : ℕ) where
  source : ℕ
  source_mem : source ∈ sectionInputs27 X
  steps : ℕ
  steps_le : steps ≤ H
  firstReturn : FirstReturnAtTime27 steps source
  uncovered :
    ∀ edge : DefectLexReturnEdge27 C.stateCount,
      edge ∈ C.edges →
        ¬ C.EdgeCompatible edge
          (FrontierSuper.iter FrontierSuper.shortcut steps source) source

/-- Failure of bounded semantic coverage is exactly the existence of one finite
uncovered-return witness. -/
theorem not_boundedFirstReturnCoverage27_iff_failureWitness
    (C : DefectLexReturnCertificate27) (X H : ℕ) :
    (¬ BoundedFirstReturnCoverage27 C X H) ↔
      Nonempty (FirstReturnCoverageFailureWitness27 C X H) := by
  classical
  constructor
  · intro hnot
    unfold BoundedFirstReturnCoverage27 at hnot
    push_neg at hnot
    rcases hnot with
      ⟨n, hn, steps, hsteps, hfirst, huncovered⟩
    exact ⟨{
      source := n
      source_mem := hn
      steps := steps
      steps_le := hsteps
      firstReturn := hfirst
      uncovered := huncovered
    }⟩
  · rintro ⟨w⟩ hcoverage
    obtain ⟨edge, hedge, hcompatible⟩ :=
      hcoverage w.source w.source_mem w.steps w.steps_le w.firstReturn
    exact w.uncovered edge hedge hcompatible

/-- The scalar diagonal obstruction: zero means that the finite square passes;
one means that it fails. -/
def diagonalFirstReturnCoverageDefect27
    (C : DefectLexReturnCertificate27) (N : ℕ) : ℕ :=
  if diagonalFirstReturnCoverageCheck27 C N = true then 0 else 1

/-- Zero scalar defect is exactly successful finite diagonal coverage. -/
theorem diagonalFirstReturnCoverageDefect27_eq_zero_iff
    (C : DefectLexReturnCertificate27) (N : ℕ) :
    diagonalFirstReturnCoverageDefect27 C N = 0 ↔
      diagonalFirstReturnCoverageCheck27 C N = true := by
  unfold diagonalFirstReturnCoverageDefect27
  by_cases h : diagonalFirstReturnCoverageCheck27 C N = true <;>
    simp [h]

/-- Unit scalar defect is exactly finite diagonal failure. -/
theorem diagonalFirstReturnCoverageDefect27_eq_one_iff
    (C : DefectLexReturnCertificate27) (N : ℕ) :
    diagonalFirstReturnCoverageDefect27 C N = 1 ↔
      diagonalFirstReturnCoverageCheck27 C N = false := by
  unfold diagonalFirstReturnCoverageDefect27
  cases h : diagonalFirstReturnCoverageCheck27 C N <;> simp [h]

/-- Unit scalar defect is equivalently the existence of an explicit finite
uncovered first return. -/
theorem diagonalFirstReturnCoverageDefect27_eq_one_iff_failureWitness
    (C : DefectLexReturnCertificate27) (N : ℕ) :
    diagonalFirstReturnCoverageDefect27 C N = 1 ↔
      Nonempty (FirstReturnCoverageFailureWitness27 C N N) := by
  constructor
  · intro hdefect
    have hfail : diagonalFirstReturnCoverageCheck27 C N = false :=
      (diagonalFirstReturnCoverageDefect27_eq_one_iff C N).mp hdefect
    apply (not_boundedFirstReturnCoverage27_iff_failureWitness C N N).mp
    intro hcoverage
    have htrue : diagonalFirstReturnCoverageCheck27 C N = true := by
      change boundedFirstReturnCoverageCheck27 C N N = true
      exact boundedFirstReturnCoverageCheck27_complete hcoverage
    have hFalse : False := by
      simpa [hfail] using htrue
    exact hFalse.elim
  · intro hwitness
    apply (diagonalFirstReturnCoverageDefect27_eq_one_iff C N).mpr
    cases hcheck : diagonalFirstReturnCoverageCheck27 C N with
    | false => exact hcheck
    | true =>
        have hcoverage : BoundedFirstReturnCoverage27 C N N := by
          apply boundedFirstReturnCoverageCheck27_sound
          change boundedFirstReturnCoverageCheck27 C N N = true at hcheck
          exact hcheck
        have hnotCoverage : ¬ BoundedFirstReturnCoverage27 C N N :=
          (not_boundedFirstReturnCoverage27_iff_failureWitness C N N).mpr
            hwitness
        exact False.elim (hnotCoverage hcoverage)

/-- The scalar defect is monotone nondecreasing with the diagonal scale. -/
theorem diagonalFirstReturnCoverageDefect27_mono
    (C : DefectLexReturnCertificate27)
    {N M : ℕ} (hNM : N ≤ M) :
    diagonalFirstReturnCoverageDefect27 C N ≤
      diagonalFirstReturnCoverageDefect27 C M := by
  cases hN : diagonalFirstReturnCoverageCheck27 C N with
  | false =>
      have hM : diagonalFirstReturnCoverageCheck27 C M = false :=
        diagonalFirstReturnCoverageCheck27_false_mono C hNM hN
      simp [diagonalFirstReturnCoverageDefect27, hN, hM]
  | true =>
      simp [diagonalFirstReturnCoverageDefect27, hN]

/-- Every diagonal scalar defect vanishes. -/
def AllDiagonalFirstReturnCoverageDefectsZero27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ N : ℕ, diagonalFirstReturnCoverageDefect27 C N = 0

/-- Zero scalar defects occur at arbitrarily large diagonal scales. -/
def CofinalZeroDiagonalFirstReturnCoverageDefects27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧
      diagonalFirstReturnCoverageDefect27 C N = 0

/-- A persistent finite obstruction from some scale onward. -/
def PersistentDiagonalFirstReturnCoverageDefect27
    (C : DefectLexReturnCertificate27) : Prop :=
  ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
      diagonalFirstReturnCoverageDefect27 C N = 1

/-- All-zero scalar defects are exactly successful checks on every diagonal
square. -/
theorem allDiagonalFirstReturnCoverageDefectsZero27_iff_checks
    (C : DefectLexReturnCertificate27) :
    AllDiagonalFirstReturnCoverageDefectsZero27 C ↔
      AllDiagonalFirstReturnCoverageChecks27 C := by
  constructor
  · intro hzero N
    exact (diagonalFirstReturnCoverageDefect27_eq_zero_iff C N).mp
      (hzero N)
  · intro hchecks N
    exact (diagonalFirstReturnCoverageDefect27_eq_zero_iff C N).mpr
      (hchecks N)

/-- Cofinal zero scalar defects are exactly the earlier cofinal diagonal-check
condition. -/
theorem cofinalZeroDiagonalFirstReturnCoverageDefects27_iff_checks
    (C : DefectLexReturnCertificate27) :
    CofinalZeroDiagonalFirstReturnCoverageDefects27 C ↔
      CofinalDiagonalFirstReturnCoverageChecks27 C := by
  constructor
  · intro hzero N₀
    obtain ⟨N, hN, hdefect⟩ := hzero N₀
    exact ⟨N, hN,
      (diagonalFirstReturnCoverageDefect27_eq_zero_iff C N).mp hdefect⟩
  · intro hchecks N₀
    obtain ⟨N, hN, hcheck⟩ := hchecks N₀
    exact ⟨N, hN,
      (diagonalFirstReturnCoverageDefect27_eq_zero_iff C N).mpr hcheck⟩

/-- Because the scalar defect is monotone, cofinally many zeros force every
scale to have zero defect. -/
theorem allDiagonalFirstReturnCoverageDefectsZero27_iff_cofinalZero
    (C : DefectLexReturnCertificate27) :
    AllDiagonalFirstReturnCoverageDefectsZero27 C ↔
      CofinalZeroDiagonalFirstReturnCoverageDefects27 C := by
  constructor
  · intro hall N₀
    exact ⟨N₀, le_rfl, hall N₀⟩
  · intro hcofinal N
    obtain ⟨M, hNM, hMzero⟩ := hcofinal N
    have hle :
        diagonalFirstReturnCoverageDefect27 C N ≤
          diagonalFirstReturnCoverageDefect27 C M :=
      diagonalFirstReturnCoverageDefect27_mono C hNM
    rw [hMzero] at hle
    omega

/-- The diagonal program has a sharp finite dichotomy: either every scale
passes, or one failure occurs and persists forever. -/
theorem diagonalFirstReturnCoverageDefect27_dichotomy
    (C : DefectLexReturnCertificate27) :
    AllDiagonalFirstReturnCoverageDefectsZero27 C ∨
      PersistentDiagonalFirstReturnCoverageDefect27 C := by
  classical
  by_cases hfailure :
      ∃ N : ℕ, diagonalFirstReturnCoverageCheck27 C N = false
  · right
    obtain ⟨N₀, hN₀⟩ := hfailure
    refine ⟨N₀, ?_⟩
    intro N hN
    exact (diagonalFirstReturnCoverageDefect27_eq_one_iff C N).mpr
      (diagonalFirstReturnCoverageCheck27_false_mono C hN hN₀)
  · left
    intro N
    apply (diagonalFirstReturnCoverageDefect27_eq_zero_iff C N).mpr
    cases hN : diagonalFirstReturnCoverageCheck27 C N with
    | false => exact False.elim (hfailure ⟨N, hN⟩)
    | true => exact hN

/-- Cofinal zero scalar defect plus one checked finite edge table closes the
root shortcut Collatz statement. -/
theorem COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hzero : CofinalZeroDiagonalFirstReturnCoverageDefects27 C) :
    CollatzConjecture :=
  COFINAL_DIAGONAL_FIRST_RETURN_COVERAGE_27_IMPLIES_COLLATZ
    C hedges
      ((cofinalZeroDiagonalFirstReturnCoverageDefects27_iff_checks C).mp
        hzero)

/-- Ordinary-map form of the scalar defect closure. -/
theorem COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_PUBLISHED_COLLATZ
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hzero : CofinalZeroDiagonalFirstReturnCoverageDefects27 C) :
    PublishedOrdinaryCollatz :=
  collatzConjecture_iff_publishedOrdinaryCollatz.mp
    (COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_COLLATZ
      C hedges hzero)

/-- AHVR-facing prime-support consequence of the scalar finite-return defect. -/
theorem AHVRPNT_PRIME_SUPPORT_OF_COFINAL_ZERO_DIAGONAL_RETURN_DEFECT_27
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hzero : CofinalZeroDiagonalFirstReturnCoverageDefects27 C) :
    PrimeCoalescenceDescent :=
  primeCoalescenceDescent_of_collatzConjecture
    (COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_COLLATZ
      C hedges hzero)

/-- Failure of Collatz forces a concrete finite uncovered-return obstruction
which persists at every larger diagonal scale. -/
theorem persistentDiagonalFirstReturnCoverageDefect27_of_not_collatz
    (C : DefectLexReturnCertificate27)
    (hedges : C.check = true)
    (hnot : ¬ CollatzConjecture) :
    PersistentDiagonalFirstReturnCoverageDefect27 C := by
  rcases diagonalFirstReturnCoverageDefect27_dichotomy C with hall | hpersist
  · have hCollatz : CollatzConjecture :=
      COFINAL_ZERO_DIAGONAL_FIRST_RETURN_DEFECT_27_IMPLIES_COLLATZ
        C hedges
          ((allDiagonalFirstReturnCoverageDefectsZero27_iff_cofinalZero C).mp
            hall)
    exact False.elim (hnot hCollatz)
  · exact hpersist

end AttackOnCollatz
