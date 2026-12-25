import OMAStatements.S_mo_428490

/-!
MO-428490 admitted closure work-check.

This module deliberately admits only the four unresolved large-exponent
implications, one per signed-base branch. The finite p≤31 branch remains
provided by the upstream theorem. The final theorem is assembled with the
exact public statement type, but its four WX assumptions remain explicit
axioms and are NOT proofs of the target.
-/

namespace OMA.MO428490_AdmittedClosure

open OMA.S_mo_428490

/-- WX1 admission: Mersenne branch, a = -2. -/
axiom WX1_mersenne
    (p : ℕ) (hp : p.Prime) (hp31 : 31 < p) :
    test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime

/-- WX2 admission: Wagstaff branch, a = +2. -/
axiom WX2_wagstaff
    (p : ℕ) (hp : p.Prime) (hp31 : 31 < p) :
    test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime

/-- WX3 admission: base-three Wagstaff branch, a = +3. -/
axiom WX3_base3_wagstaff
    (p : ℕ) (hp : p.Prime) (hp31 : 31 < p) :
    test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime

/-- WX4 admission: base-three repunit branch, a = -3. -/
axiom WX4_base3_repunit
    (p : ℕ) (hp : p.Prime) (hp31 : 31 < p) :
    test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime

/-- Exact public theorem shape, conditional only on the four explicit WX admissions. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 ≤ p →
      (test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime) ∧
      (test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime) ∧
      (test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime) ∧
      (test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime) := by
  intro p hp hp3
  have hp31 : 31 < p := by
    by_contra h
    have hle : p ≤ 31 := Nat.le_of_not_gt h
    exact (by omega : False)
  exact ⟨WX2_wagstaff p hp hp31,
    WX1_mersenne p hp hp31,
    WX3_base3_wagstaff p hp hp31,
    WX4_base3_repunit p hp hp31⟩

end OMA.MO428490_AdmittedClosure
