import OMAStatements.S_mo_428490
import CHEBYSHEV_LUCAS_LEHMER.MO428490_CX
import CHEBYSHEV_LUCAS_LEHMER.MO428490_AdmittedClosure

/-!
MO-428490 conditional formal closure.

The only conjectural assumptions are CX1_mersenne, CX2_wagstaff,
CX3_base3_wagstaff, and CX4_base3_repunit imported from MO428490_CX.
No unfinished Fibonacci, Pell, quadratic-unit, Frobenius, or allocation
candidate module is imported into this isolated target.
-/

namespace OMA.MO428490Conditional

/-- Exact public statement, conditional on the four named CX assumptions. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 ≤ p →
      (OMA.S_mo_428490.test 2 7 3 (p : ℤ) p →
        (OMA.S_mo_428490.N 2 p).natAbs.Prime) ∧
      (OMA.S_mo_428490.test (-2) 7 3 (p : ℤ) p →
        (OMA.S_mo_428490.N (-2) p).natAbs.Prime) ∧
      (OMA.S_mo_428490.test 3 52 4 (OMA.S_mo_428490.N 3 p) p →
        (OMA.S_mo_428490.N 3 p).natAbs.Prime) ∧
      (OMA.S_mo_428490.test (-3) 52 4 (OMA.S_mo_428490.N (-3) p) p →
        (OMA.S_mo_428490.N (-3) p).natAbs.Prime) :=
  OMA.MO428490_AdmittedClosure.main

#print axioms main

end OMA.MO428490Conditional
