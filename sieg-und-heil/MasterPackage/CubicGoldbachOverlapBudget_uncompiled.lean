import MasterPackage.CubicGoldbachFactorOverlap_uncompiled

set_option autoImplicit false

open scoped BigOperators

namespace MasterPackage.CubicGoldbachOverlapBudget

open ExactSieveWindowEdges CubicGoldbachReflectionEdges
open CubicGoldbachFactorOverlap

/-!
SOURCE ONLY — UNCOMPILED.

A factor cell (p,r) lives in [p^2,N-r^2], and for distinct prime
factors any two points in the cell differ by at least p*r.
This gives an explicit floor-capacity upper bound, zero whenever the
two least-factor squares cannot fit. Equal-factor cells use the
exact restricted Goldbach divisor descent instead.

The lower budget is the sum of the diagonal cells. The upper budget
adds the capacities of all off-diagonal cells. These yield an exact
two-sided interval for the Goldbach ledger and a necessary condition
for a failed Goldbach representation. Neither budget is asserted
to establish eventual positivity.
-/

theorem cell_square_bounds (A N p r n : ℕ)
    (h : n ∈ overlapCell A N p r) :
    p^2 ≤ n ∧ r^2 ≤ N-n := by
  obtain ⟨_,hL,hR⟩ := mem_overlapCell_data A N p r n h
  obtain ⟨_,_,_,hp,he⟩ := (mem_lateFactors_iff A n p).mp hL
  obtain ⟨_,_,_,hr,hre⟩ := (mem_lateFactors_iff A (N-n) r).mp hR
  constructor
  · calc
      p^2 = p*p := by ring
      _ ≤ p*(n/p) := Nat.mul_le_mul_left p hp
      _ = n := he.symm
  · calc
      r^2 = r*r := by ring
      _ ≤ r*((N-n)/r) := Nat.mul_le_mul_left r hr
      _ = N-n := hre.symm

theorem cell_empty_of_square_budget (A N p r : ℕ)
    (h : N < p^2+r^2) :
    overlapCell A N p r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨hl,hr⟩ := cell_square_bounds A N p r n hn
  have hnN := (mem_overlapCell_data A N p r n hn).1
  omega

def offDiagonalCapacity (N p r : ℕ) : ℕ :=
  if p^2+r^2 ≤ N then (N-p^2-r^2)/(p*r)+1 else 0

/-- Count by quotient blocks after translating the left endpoint to p^2.
This removes the unused initial interval from the spacing estimate. -/
theorem DISTINCT_FACTOR_CELL_SHARP_CAPACITY
    (A N p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (overlapCell A N p r).card ≤ offDiagonalCapacity N p r := by
  classical
  by_cases hfit : p^2+r^2 ≤ N
  · rw [offDiagonalCapacity,if_pos hfit]
    let d := p*r
    let l := p^2
    let W := N-p^2-r^2
    have hd : 0 < d := Nat.mul_pos hp.pos hr.pos
    have hcard : (overlapCell A N p r).card ≤
        (Finset.range (W/d+1)).card := by
      apply Finset.card_le_card_of_injOn (fun n : ℕ => (n-l)/d)
      · intro n hn
        obtain ⟨hl,hr⟩ := cell_square_bounds A N p r n hn
        have hnN := (mem_overlapCell_data A N p r n hn).1
        have hwidth : n-l ≤ W := by
          dsimp [l,W]
          omega
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right hwidth))
      · intro n hn m hm he
        have hnL : l ≤ n := (cell_square_bounds A N p r n hn).1
        have hmL : l ≤ m := (cell_square_bounds A N p r m hm).1
        change (n-l)/d = (m-l)/d at he
        rcases lt_trichotomy n m with hlt | heq | hgt
        · have hs : d ≤ m-n :=
            DISTINCT_FACTOR_CELL_SPACING A N p r n m hp hr hne hn hm hlt
          have hn' := Nat.mod_add_div (n-l) d
          have hm' := Nat.mod_add_div (m-l) d
          have hmod := Nat.mod_lt (m-l) hd
          rw [← he] at hm'
          omega
        · exact heq
        · have hs : d ≤ n-m :=
            DISTINCT_FACTOR_CELL_SPACING A N p r m n hp hr hne hm hn hgt
          have hn' := Nat.mod_add_div (n-l) d
          have hm' := Nat.mod_add_div (m-l) d
          have hmod := Nat.mod_lt (n-l) hd
          rw [he] at hn'
          omega
    simpa [d,W] using hcard
  · rw [offDiagonalCapacity,if_neg hfit,
      cell_empty_of_square_budget A N p r (lt_of_not_ge hfit)]
    simp

/-- At the cubic cutoff every distinct-factor cell has at most A+1 points.
This is only a per-cell bound, not a bound on the number of cells. -/
theorem DISTINCT_CUBIC_CELL_COUNT_LE_CUTOFF
    (A N p r : ℕ) (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hAp : A < p) (hAr : A < r) (hCube : N < (A+1)^3) :
    (overlapCell A N p r).card ≤ A+1 := by
  have hdiv : N/(p*r) < A+1 := by
    by_contra hn
    have hle : A+1 ≤ N/(p*r) := le_of_not_gt hn
    have hsq : (A+1)^2 ≤ p*r := by
      simpa only [pow_two] using
        Nat.mul_le_mul (Nat.succ_le_of_lt hAp) (Nat.succ_le_of_lt hAr)
    have hprod : (A+1)^3 ≤ (p*r)*(N/(p*r)) := by
      rw [pow_succ]
      exact Nat.mul_le_mul hsq hle
    have hcancel := Nat.mod_add_div N (p*r)
    omega
  have hcap := DISTINCT_FACTOR_CELL_COUNT_BOUND A N p r hp hr hne
  omega

def cellUpperBudget (N p r : ℕ) : ℕ :=
  if p = r then
    if p ∣ N then (restrictedGoldbachPairs p (N/p)).card else 0
  else offDiagonalCapacity N p r

def totalOverlapUpperBudget (A N : ℕ) : ℕ :=
  ∑ i ∈ overlapIndices A N, cellUpperBudget N i.1 i.2

theorem OVERLAP_LE_EXPLICIT_FACTOR_BUDGET (A N : ℕ) :
    (faultOverlap A N).card ≤ totalOverlapUpperBudget A N := by
  classical
  rw [OVERLAP_COUNT_EQ_FACTOR_CELL_SUM]
  unfold totalOverlapUpperBudget
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hp,hr⟩ := Finset.mem_product.mp hi
  obtain ⟨hpI,hpPrime⟩ := Finset.mem_filter.mp hp
  have hrPrime := (Finset.mem_filter.mp hr).2
  have hAp : A < i.1 := by
    have h := (Finset.mem_Icc.mp hpI).1
    omega
  by_cases he : i.1 = i.2
  · unfold cellUpperBudget
    rw [if_pos he,← he]
    exact (DIAGONAL_CELL_COUNT A N i.1 hpPrime hAp).le
  · rw [cellUpperBudget,if_neg he]
    exact DISTINCT_FACTOR_CELL_SHARP_CAPACITY A N i.1 i.2 hpPrime hrPrime he

/-- The diagonal descent and the explicit off-diagonal capacities enclose
the exact signed Goldbach ledger. All terms are nonnegative integers. -/
theorem CUBIC_GOLDBACH_TWO_SIDED_FACTOR_LEDGER
    (A N : ℕ) (hCube : N < (A+1)^3) :
    (earlyGoldbachPairs A N).card + divisorReflectionCorrection A N ≤
        (goldbachWheelPairs N).card + 2*(leftSemiprimeFaults A N).card ∧
      (goldbachWheelPairs N).card + 2*(leftSemiprimeFaults A N).card ≤
        (earlyGoldbachPairs A N).card + totalOverlapUpperBudget A N := by
  have hl := DIVISOR_CORRECTION_LE_OVERLAP A N
  have hu := OVERLAP_LE_EXPLICIT_FACTOR_BUDGET A N
  have he := GOLDBACH_CUBIC_REFLECTION_LEDGER A N hCube
  unfold faultOverlap at hl hu
  constructor <;> omega

/-- A hypothetical Goldbach failure forces the semiprime-loss count to
lie between the two explicit factor budgets. This is a necessary
condition only; no existence of a failed Goldbach integer is asserted. -/
theorem CUBIC_GOLDBACH_FAILURE_FACTOR_SANDWICH
    (A N : ℕ) (hCube : N < (A+1)^3)
    (hn : ¬ GoldbachConjecture.FiniteCore.HasPrimePair N) :
    (earlyGoldbachPairs A N).card + divisorReflectionCorrection A N ≤
        2*(leftSemiprimeFaults A N).card ∧
      2*(leftSemiprimeFaults A N).card ≤
        (earlyGoldbachPairs A N).card + totalOverlapUpperBudget A N := by
  have hz : (goldbachWheelPairs N).card = 0 := by
    by_contra h
    exact hn ((GOLDBACH_WHEEL_POS_IFF_PAIR N).mp (Nat.pos_of_ne_zero h))
  have h := CUBIC_GOLDBACH_TWO_SIDED_FACTOR_LEDGER A N hCube
  simpa [hz] using h

end MasterPackage.CubicGoldbachOverlapBudget

#print axioms MasterPackage.CubicGoldbachOverlapBudget.DISTINCT_FACTOR_CELL_SHARP_CAPACITY
#print axioms MasterPackage.CubicGoldbachOverlapBudget.DISTINCT_CUBIC_CELL_COUNT_LE_CUTOFF
#print axioms MasterPackage.CubicGoldbachOverlapBudget.OVERLAP_LE_EXPLICIT_FACTOR_BUDGET
#print axioms MasterPackage.CubicGoldbachOverlapBudget.CUBIC_GOLDBACH_TWO_SIDED_FACTOR_LEDGER
#print axioms MasterPackage.CubicGoldbachOverlapBudget.CUBIC_GOLDBACH_FAILURE_FACTOR_SANDWICH
