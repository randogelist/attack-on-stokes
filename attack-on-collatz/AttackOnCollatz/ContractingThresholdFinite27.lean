import AttackOnCollatz.LeastBadReturnEquivalence27

/-!
# Finite contracting-threshold reduction

For a contracting canonical affine prefix

    A * n + C = D * m,    A < D,

the least-bad nondecrease condition is

    (D - A) * n <= C.

Since `D - A >= 1`, every such source satisfies `n <= C`.  Thus the
contracting side of the sharp least-bad obstruction is a finite, explicit set
for each prefix `(k,r)`: section points with the prescribed dyadic residue in
`Finset.range (prefixShift k r + 1)`.

After these finite candidate sets are cleared, failure of Collatz is exactly an
expanding first-return obstruction with strict two-adic defect-valuation
descent.  This module does not clear all candidate sets and does not exclude
the expanding obstruction.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- A contracting threshold exception is bounded by the affine shift. -/
theorem source_le_prefixShift_of_contracting_threshold {k r n : ℕ}
    (hContract : prefixNumerator k r < prefixDenominator k)
    (hThreshold :
      (prefixDenominator k - prefixNumerator k r) * n ≤
        prefixShift k r) :
    n ≤ prefixShift k r := by
  have hgap :
      1 ≤ prefixDenominator k - prefixNumerator k r := by
    omega
  calc
    n = 1 * n := by simp
    _ ≤ (prefixDenominator k - prefixNumerator k r) * n :=
      Nat.mul_le_mul_right n hgap
    _ ≤ prefixShift k r := hThreshold

/-- Explicit finite source set for one contracting prefix. -/
noncomputable def contractingThresholdCandidates27 (k r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (prefixShift k r + 1)).filter (fun n =>
    n % prefixDenominator k = r ∧ TwentyModTwentySeven n)

/-- Every contracting least-bad threshold source belongs to the explicit finite
candidate set for its canonical prefix. -/
theorem mem_contractingThresholdCandidates27 {k r n : ℕ}
    (hmod : n % prefixDenominator k = r)
    (hsection : TwentyModTwentySeven n)
    (hContract : prefixNumerator k r < prefixDenominator k)
    (hThreshold :
      (prefixDenominator k - prefixNumerator k r) * n ≤
        prefixShift k r) :
    n ∈ contractingThresholdCandidates27 k r := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨?_, hmod, hsection⟩
  simp only [Finset.mem_range]
  exact Nat.lt_succ_of_le
    (source_le_prefixShift_of_contracting_threshold hContract hThreshold)

/-- All finite contracting candidates for one canonical prefix reach `1`. -/
def ContractingThresholdCandidatesCleared27 (k r : ℕ) : Prop :=
  ∀ n : ℕ, n ∈ contractingThresholdCandidates27 k r → ReachesOne n

/-- Proof-carrying finite clearance certificate for one prefix. -/
structure ContractingThresholdClearanceCert27 (k r : ℕ) where
  steps : ℕ → ℕ
  checked :
    ∀ n : ℕ, n ∈ contractingThresholdCandidates27 k r →
      iterate (steps n) n = 1

/-- A proof-carrying finite certificate clears its prefix candidate set. -/
theorem ContractingThresholdClearanceCert27.sound {k r : ℕ}
    (cert : ContractingThresholdClearanceCert27 k r) :
    ContractingThresholdCandidatesCleared27 k r := by
  intro n hn
  exact ⟨cert.steps n, cert.checked n hn⟩

/-- Global finite-side obligation.  Only canonical residues and contracting
positive-depth prefixes need certificates.  Each individual obligation is a
finite set bounded by `prefixShift k r`. -/
def AllContractingThresholdCandidatesCleared27 : Prop :=
  ∀ k r : ℕ,
    0 < k →
    r < prefixDenominator k →
    prefixNumerator k r < prefixDenominator k →
    ContractingThresholdCandidatesCleared27 k r

/-- Once all finite contracting candidate sets are cleared, every sharp
least-bad obstruction lies on the expanding defect-valuation branch. -/
theorem SharpLeastBadReturnObstruction27.expandingResidual_of_contractingCleared
    (obstruction : SharpLeastBadReturnObstruction27)
    (hClear : AllContractingThresholdCandidatesCleared27) :
    let r := obstruction.source % prefixDenominator obstruction.depth
    prefixDenominator obstruction.depth ≤
        prefixNumerator obstruction.depth r ∧
      padicValNat 2
          (prefixExpansionDefect obstruction.depth r obstruction.target) <
        padicValNat 2
          (prefixExpansionDefect obstruction.depth r obstruction.source) := by
  let r := obstruction.source % prefixDenominator obstruction.depth
  have hr : r < prefixDenominator obstruction.depth := by
    exact Nat.mod_lt _ (prefixDenominator_pos obstruction.depth)
  have hres := obstruction.residual
  dsimp [r] at hres ⊢
  rcases hres with hContract | hExpand
  · have hmem :
        obstruction.source ∈
          contractingThresholdCandidates27 obstruction.depth
            (obstruction.source % prefixDenominator obstruction.depth) :=
      mem_contractingThresholdCandidates27
        (n := obstruction.source)
        (k := obstruction.depth)
        (r := obstruction.source % prefixDenominator obstruction.depth)
        rfl obstruction.badSource.1 hContract.1 hContract.2
    have hcleared :
        ContractingThresholdCandidatesCleared27 obstruction.depth
          (obstruction.source % prefixDenominator obstruction.depth) :=
      hClear obstruction.depth
        (obstruction.source % prefixDenominator obstruction.depth)
        obstruction.depth_pos hr hContract.1
    exact False.elim
      (obstruction.badSource.2 (hcleared obstruction.source hmem))
  · exact hExpand

/-- Existence of a sharp obstruction whose residual branch is expanding with
strict two-adic defect-valuation descent. -/
def HasExpandingLeastBadReturnObstruction27 : Prop :=
  ∃ obstruction : SharpLeastBadReturnObstruction27,
    let r := obstruction.source % prefixDenominator obstruction.depth
    prefixDenominator obstruction.depth ≤
        prefixNumerator obstruction.depth r ∧
      padicValNat 2
          (prefixExpansionDefect obstruction.depth r obstruction.target) <
        padicValNat 2
          (prefixExpansionDefect obstruction.depth r obstruction.source)

/-- Finite contracting clearance turns any sharp obstruction into an expanding
valuation-descent obstruction. -/
theorem hasExpandingLeastBadReturnObstruction27_of_contractingCleared
    (hClear : AllContractingThresholdCandidatesCleared27)
    (hSharp : HasSharpLeastBadReturnObstruction27) :
    HasExpandingLeastBadReturnObstruction27 := by
  obtain ⟨obstruction⟩ := hSharp
  exact ⟨obstruction,
    obstruction.expandingResidual_of_contractingCleared hClear⟩

/-- After finite contracting clearance, Collatz is exactly absence of an
expanding least-bad defect-valuation obstruction. -/
theorem COLLATZ_IFF_NO_EXPANDING_LEAST_BAD_RETURN_OBSTRUCTION_27
    (hClear : AllContractingThresholdCandidatesCleared27) :
    CollatzConjecture ↔ ¬ HasExpandingLeastBadReturnObstruction27 := by
  constructor
  · intro hCollatz hExpand
    have hNoSharp :=
      COLLATZ_IFF_NO_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27.mp hCollatz
    obtain ⟨obstruction, _hres⟩ := hExpand
    exact hNoSharp ⟨obstruction⟩
  · intro hNoExpand
    apply COLLATZ_IFF_NO_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27.mpr
    intro hSharp
    exact hNoExpand
      (hasExpandingLeastBadReturnObstruction27_of_contractingCleared
        hClear hSharp)

/-- Negated form of the finite-side reduction. -/
theorem NOT_COLLATZ_IFF_EXPANDING_LEAST_BAD_RETURN_OBSTRUCTION_27
    (hClear : AllContractingThresholdCandidatesCleared27) :
    (¬ CollatzConjecture) ↔ HasExpandingLeastBadReturnObstruction27 := by
  constructor
  · intro hnot
    exact hasExpandingLeastBadReturnObstruction27_of_contractingCleared
      hClear
      (NOT_COLLATZ_IFF_SHARP_LEAST_BAD_RETURN_OBSTRUCTION_27.mp hnot)
  · intro hExpand hCollatz
    exact (COLLATZ_IFF_NO_EXPANDING_LEAST_BAD_RETURN_OBSTRUCTION_27
      hClear).mp hCollatz hExpand

end AttackOnCollatz
