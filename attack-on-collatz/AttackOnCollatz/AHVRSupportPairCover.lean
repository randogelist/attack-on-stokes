import AttackOnCollatz.AHVRSupportMazurPublished

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace AttackOnCollatz

/-!
# Finite prime-pair exceptional-mass reduction

The existing finite dynamics theorem bounds a minimum mismatch between `n` and
`n+d` by three explicit events: a small starting value, a heavy parity row, and
a bad balanced-coalescence residue. This module lifts that pointwise inequality
to the ordered-prime-pair mismatch probability.

The only remaining two-point input is then the vanishing of one explicit
prime-pair exceptional mass along a moving integer schedule satisfying the
finite scale inequality.
-/

/-- The three-term finite row cover from the Collatz dynamics argument. -/
def pairRowCoverIndicator (B t j n d : ℕ) : ℝ :=
  (if n ≤ B then 1 else 0) +
  (if n % (2 ^ (10 * j)) ∈ heavyResidues j then 1 else 0) +
  (if n % (2 ^ t) ∈ badCoalescenceResidues t d then 1 else 0)

/-- Symmetric exceptional cover for an ordered pair. The smaller start is used
with the positive gap to the larger start. -/
def pairExceptionalIndicator (B t j p q : ℕ) : ℝ :=
  if p = q then 0
  else if p < q then pairRowCoverIndicator B t j p (q - p)
  else pairRowCoverIndicator B t j q (p - q)

/-- Ordered-prime-pair exceptional mass. -/
def pairExceptionalMass (X B t j : ℕ) : ℝ :=
  primePairMean X (pairExceptionalIndicator B t j)

/-- Exact integer scale inequality required by `disagreement_indicator_le`. -/
def PairCoverScale (X B t j : ℕ) : Prop :=
  2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) ≤
    2 ^ (10 * j) * B

theorem pairRowCoverIndicator_nonneg (B t j n d : ℕ) :
    0 ≤ pairRowCoverIndicator B t j n d := by
  unfold pairRowCoverIndicator
  split_ifs <;> norm_num

theorem pairExceptionalIndicator_nonneg (B t j p q : ℕ) :
    0 ≤ pairExceptionalIndicator B t j p q := by
  unfold pairExceptionalIndicator
  split_ifs <;> first
  | norm_num
  | exact pairRowCoverIndicator_nonneg B t j p (q - p)
  | exact pairRowCoverIndicator_nonneg B t j q (p - q)

theorem pairExceptionalMass_nonneg (X B t j : ℕ) :
    0 ≤ pairExceptionalMass X B t j := by
  unfold pairExceptionalMass primePairMean
  apply mul_nonneg (sq_nonneg _)
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  exact pairExceptionalIndicator_nonneg B t j p q

/-- Pointwise finite mismatch cover for any two starts at most `X`. -/
theorem differentMinimumIndicator_le_pairExceptionalIndicator
    (hCoal : Coalescence2026)
    (X B t j p q : ℕ) (hpX : p ≤ X) (hqX : q ≤ X)
    (hScale : PairCoverScale X B t j) :
    differentMinimumIndicator p q ≤
      pairExceptionalIndicator B t j p q := by
  have hScale' :
      2 ^ t * (3 ^ (6 * j) * (X + 2 ^ (10 * j))) ≤
        2 ^ (10 * j) * B := by
    simpa [PairCoverScale] using hScale
  by_cases hpqEq : p = q
  · simp [differentMinimumIndicator, pairExceptionalIndicator, hpqEq]
  by_cases hpq : p < q
  · have hd : 0 < q - p := by omega
    have hsum : p + (q - p) = q := by omega
    have hrow := disagreement_indicator_le
      hCoal X B t j p (q - p) hpX hd hScale'
    rw [hsum] at hrow
    simpa [differentMinimumIndicator, pairExceptionalIndicator,
      pairRowCoverIndicator, hpqEq, hpq] using hrow
  · have hqp : q < p := by omega
    have hd : 0 < p - q := by omega
    have hsum : q + (p - q) = p := by omega
    have hrow := disagreement_indicator_le
      hCoal X B t j q (p - q) hqX hd hScale'
    rw [hsum] at hrow
    simpa [differentMinimumIndicator, pairExceptionalIndicator,
      pairRowCoverIndicator, hpqEq, hpq, eq_comm] using hrow

/-- The literal prime-pair mismatch probability is bounded by the exceptional
mass whenever the finite scale inequality holds. -/
theorem primeMinimumPairDefect_le_pairExceptionalMass
    (hCoal : Coalescence2026)
    (X B t j : ℕ) (hScale : PairCoverScale X B t j) :
    primeMinimumPairDefectAt X ≤ pairExceptionalMass X B t j := by
  unfold primeMinimumPairDefectAt pairExceptionalMass
  apply primePairMean_mono
  intro p hp q hq
  have hpX : p ≤ X :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hqX : q ≤ X :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  exact differentMinimumIndicator_le_pairExceptionalIndicator
    hCoal X B t j p q hpX hqX hScale

/-- Moving integer choices for the finite barrier and the two dyadic depths. -/
structure PairCoverSchedule where
  barrier : ℕ → ℕ
  coalescenceDepth : ℕ → ℕ
  heavyDepth : ℕ → ℕ

/-- Exact remaining pair-correlation provider: eventually the finite scale
inequality holds and the corresponding exceptional mass tends to zero. -/
def CollatzMovingPairExceptionalMassZero : Prop :=
  ∃ schedule : PairCoverSchedule,
    (∀ᶠ X : ℕ in atTop,
      PairCoverScale X (schedule.barrier X)
        (schedule.coalescenceDepth X) (schedule.heavyDepth X)) ∧
    Tendsto
      (fun X : ℕ =>
        pairExceptionalMass X (schedule.barrier X)
          (schedule.coalescenceDepth X) (schedule.heavyDepth X))
      atTop (𝓝 0)

/-- The explicit exceptional-mass provider yields the direct pair-defect H2
contract. -/
theorem maskedMovingPairDefectH2_of_exceptionalMass
    (hCoal : BalancedCoalescenceEstimate)
    (hExceptional : CollatzMovingPairExceptionalMassZero) :
    CollatzMaskedMovingPairDefectH2 := by
  obtain ⟨schedule, hScale, hTendsto⟩ := hExceptional
  let majorant : ℕ → ℝ := fun X =>
    pairExceptionalMass X (schedule.barrier X)
      (schedule.coalescenceDepth X) (schedule.heavyDepth X)
  refine
    { defectMajorant := majorant
      majorant_nonneg := ?_
      majorant_tendsto_zero := ?_
      pair_defect_le := ?_ }
  · intro X
    exact pairExceptionalMass_nonneg X (schedule.barrier X)
      (schedule.coalescenceDepth X) (schedule.heavyDepth X)
  · simpa [majorant] using hTendsto
  · filter_upwards [hScale] with X hXScale
    exact primeMinimumPairDefect_le_pairExceptionalMass
      (coalescence2026_of_estimate hCoal) X (schedule.barrier X)
      (schedule.coalescenceDepth X) (schedule.heavyDepth X) hXScale

/-- Native coalescence specialization of the exceptional-mass reduction. -/
theorem native_maskedMovingPairDefectH2_of_exceptionalMass
    (hExceptional : CollatzMovingPairExceptionalMassZero) :
    CollatzMaskedMovingPairDefectH2 :=
  maskedMovingPairDefectH2_of_exceptionalMass
    native_balancedCoalescenceEstimate hExceptional

/-- Literature-aligned ordinary-Collatz closure from the explicit moving
prime-pair exceptional mass. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_EXCEPTIONAL_MASS_CLOSURE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hExceptional : CollatzMovingPairExceptionalMassZero) :
    PublishedOrdinaryCollatz :=
  AHVRPNT_MAZUR_PUBLISHED_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    hMazur hVariance
    (native_maskedMovingPairDefectH2_of_exceptionalMass hExceptional)

end AttackOnCollatz
