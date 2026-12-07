import AttackOnCollatz.OneInputFrontier

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnCollatz

/-!
# AHVRPNT / Mazur support core for Collatz

This module records the actual orbit-minimum statistics used by the proposed
AHVRPNT support route.  All non-elementary mathematical inputs remain explicit
propositions.  In particular, no Mazur density theorem, AHVR support theorem,
or moving two-point estimate is asserted here.
-/

/-- The positive-input Collatz statement expressed through the actual infinite
orbit minimum already used by the package. -/
def OrbitMinimumCollatz : Prop :=
  ∀ n : ℕ, 0 < n → orbitMinimum n = 1

/-- Indicator that an orbit minimum is not the good value `1`. -/
def badMinimumIndicator (k : ℕ) : ℝ :=
  if k = 1 then 0 else 1

theorem badMinimumIndicator_bounded :
    BoundedObservable badMinimumIndicator := by
  intro k
  unfold badMinimumIndicator
  split <;> norm_num

/-- Uniform-integer mass of starts whose orbit minimum is not `1`. -/
def integerBadMass (X : ℕ) : ℝ :=
  integerMean X (fun n => badMinimumIndicator (orbitMinimum n))

/-- Uniform-prime mass of starts whose orbit minimum is not `1`. -/
def primeBadMass (X : ℕ) : ℝ :=
  primeMean X (fun n => badMinimumIndicator (orbitMinimum n))

/-- The weakest prime-support condition needed by the Mazur amplification:
there are arbitrarily large cutoffs at which the bad-prime proportion is as
small as desired. -/
def PrimeBadSupportCofinalZero : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ,
    ∃ X : ℕ, X₀ ≤ X ∧ primeBadMass X ≤ ε

/-- Exact quantitative interface needed from Mazur's predecessor-density
result after adapting ordinary and shortcut Collatz conventions. -/
def MazurBadDensityGap : Prop :=
  ¬ OrbitMinimumCollatz →
    ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X → δ ≤ integerBadMass X

/-- Scalar absorption for the project's total-variation rate.  This is kept
explicit so that the support closure does not hide an asymptotic lemma. -/
def CollatzRateAbsorption : Prop :=
  ∀ C δ : ℝ, 0 < C → 0 < δ →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → C * rate X < δ

/-- Quadratic purity of the prime orbit-minimum distribution at cutoff `X`. -/
def primeMinimumPurityAt (X : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (X + 1), (primeMinimumMass X k) ^ 2

/-- Asymptotic concentration of the prime orbit-minimum law at a single atom. -/
def PrimeMinimumPurity : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      1 - ε ≤ primeMinimumPurityAt X

/-- Collatz itself makes the bad-prime support identically zero. -/
theorem primeBadSupportCofinalZero_of_collatz
    (hCollatz : OrbitMinimumCollatz) :
    PrimeBadSupportCofinalZero := by
  intro ε hε X₀
  refine ⟨X₀, le_rfl, ?_⟩
  have hsum :
      (∑ p ∈ primesUpTo X₀,
        badMinimumIndicator (orbitMinimum p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hpStarts : p ∈ starts X₀ := (Finset.mem_filter.mp hp).1
    have hpPos : 0 < p := by
      have hpOne : 1 ≤ p := (Finset.mem_Icc.mp hpStarts).1
      omega
    simp [badMinimumIndicator, hCollatz p hpPos]
  have hzero : primeBadMass X₀ = 0 := by
    unfold primeBadMass primeMean
    rw [hsum]
    simp
  rw [hzero]
  exact hε.le

/-- Mazur's eventual bad-integer density gap, the total-variation estimate,
and cofinal vanishing of the bad-prime support force Collatz. -/
theorem orbitMinimumCollatz_of_prime_bad_support
    (hMazur : MazurBadDensityGap)
    (hRate : CollatzRateAbsorption)
    (hTV : TotalVariationBound)
    (hPrime : PrimeBadSupportCofinalZero) :
    OrbitMinimumCollatz := by
  by_contra hCollatz
  obtain ⟨δ, hδ, XM, hM⟩ := hMazur hCollatz
  obtain ⟨C, hC, XTV, _, hBound⟩ := hTV
  obtain ⟨XR, hR⟩ := hRate C (δ / 4) hC (by linarith)
  let Xbase : ℕ := max XM (max XTV XR)
  obtain ⟨X, hXbase, hPrimeX⟩ :=
    hPrime (δ / 4) (by linarith) Xbase
  have hXMbase : XM ≤ Xbase := by
    dsimp [Xbase]
    exact Nat.le_max_left _ _
  have hXTVbase : XTV ≤ Xbase := by
    dsimp [Xbase]
    exact (Nat.le_max_left XTV XR).trans
      (Nat.le_max_right XM (max XTV XR))
  have hXRbase : XR ≤ Xbase := by
    dsimp [Xbase]
    exact (Nat.le_max_right XTV XR).trans
      (Nat.le_max_right XM (max XTV XR))
  have hMazurX : δ ≤ integerBadMass X :=
    hM X (hXMbase.trans hXbase)
  have hRateX : C * rate X < δ / 4 :=
    hR X (hXRbase.trans hXbase)
  have hTVX :
      |primeBadMass X - integerBadMass X| ≤ C * rate X := by
    simpa [primeBadMass, integerBadMass] using
      hBound X (hXTVbase.trans hXbase)
        badMinimumIndicator badMinimumIndicator_bounded
  have hLower :
      -(C * rate X) ≤ primeBadMass X - integerBadMass X :=
    (abs_le.mp hTVX).1
  have hIntegerUpper :
      integerBadMass X ≤ primeBadMass X + C * rate X := by
    linarith
  have hIntegerSmall : integerBadMass X < δ := by
    linarith
  exact (not_lt_of_ge hMazurX) hIntegerSmall

/-- The abstract AHVR statements that remain to be supplied by the analytic
and prime-support branches. -/
structure AHVRSupportStatements where
  movingBadSupportZero : Prop
  badPoleShareZero : Prop
  maskedMovingToeplitzH2 : Prop

/-- Logical bridges from AHVR support statements to the concrete prime support
and purity predicates above.  An inhabitant supplies mathematics; the
structure itself asserts none of its fields globally. -/
structure AHVRSupportBridge (statements : AHVRSupportStatements) : Prop where
  movingToPrimeBad :
    statements.movingBadSupportZero → PrimeBadSupportCofinalZero
  poleToMoving :
    statements.badPoleShareZero → statements.movingBadSupportZero
  maskedH2ToPurity :
    statements.maskedMovingToeplitzH2 → PrimeMinimumPurity
  purityToPrimeBad :
    PrimeMinimumPurity → PrimeBadSupportCofinalZero

/-- Optional exact equivalence package for the five proposed support
formulations.  This is a receiving contract, not an asserted theorem. -/
structure AHVRSupportEquivalenceSpine
    (statements : AHVRSupportStatements) : Prop where
  collatz_iff_primeBadSupport :
    OrbitMinimumCollatz ↔ PrimeBadSupportCofinalZero
  primeBadSupport_iff_moving :
    PrimeBadSupportCofinalZero ↔ statements.movingBadSupportZero
  moving_iff_pole :
    statements.movingBadSupportZero ↔ statements.badPoleShareZero
  primeBadSupport_iff_purity :
    PrimeBadSupportCofinalZero ↔ PrimeMinimumPurity
  purity_iff_maskedH2 :
    PrimeMinimumPurity ↔ statements.maskedMovingToeplitzH2

end AttackOnCollatz
