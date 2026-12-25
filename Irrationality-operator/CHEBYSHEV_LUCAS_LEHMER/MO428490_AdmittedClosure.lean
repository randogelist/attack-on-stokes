import OMAStatements.S_mo_428490
import CHEBYSHEV_LUCAS_LEHMER.MO428490_CX

/-!
MO-428490 admitted closure work-check.

This module assembles the exact public theorem from four explicitly named
CX assumptions. The finite p≤31 branch remains provided by the upstream
theorem. The four CX declarations are conjectural assumptions with
literature provenance recorded in MO428490_CX.lean; they are not proofs
of the four implications.
-/

namespace OMA.MO428490_AdmittedClosure

open OMA.S_mo_428490

/-- CX1 wrapper: Mersenne branch, a = -2. -/
theorem WX1_mersenne
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime :=
  OMA.MO428490_CX.CX1_mersenne p hp hp3

/-- CX2 wrapper: Wagstaff branch, a = +2. -/
theorem WX2_wagstaff
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime :=
  OMA.MO428490_CX.CX2_wagstaff p hp hp3

/-- CX3 wrapper: base-three Wagstaff branch, a = +3. -/
theorem WX3_base3_wagstaff
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime :=
  OMA.MO428490_CX.CX3_base3_wagstaff p hp hp3

/-- CX4 wrapper: base-three repunit branch, a = -3. -/
theorem WX4_base3_repunit
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime :=
  OMA.MO428490_CX.CX4_base3_repunit p hp hp3

/-- Exact public theorem shape, conditional only on the four explicit WX admissions. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 ≤ p →
      (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
      (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) ∧
      (test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime) ∧
      (test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime) := by
  intro p hp hp3
  exact ⟨WX2_wagstaff p hp hp3,
    WX1_mersenne p hp hp3,
    WX3_base3_wagstaff p hp hp3,
    WX4_base3_repunit p hp hp3⟩

end OMA.MO428490_AdmittedClosure
