import OMAStatements.S_mo_428490

/-!
MO-428490 conjectural endpoints (CX).

These are explicit conjectural assumptions for conditional closure.
They are NOT claimed as theorems proved in the cited literature.

Literature provenance:
* K. S. Chua, "Chebyshev polynomials and higher order Lucas-Lehmer
  algorithm", arXiv:2010.02677 (2020):
  https://arxiv.org/abs/2010.02677
  Supplies the higher-order Chebyshev/Lucas-Lehmer framework and
  prime-local congruence machinery. It does not establish these four
  exact test-implies-prime implications.
* R. Baillie and S. S. Wagstaff Jr., "Lucas Pseudoprimes",
  Mathematics of Computation 35 (1980), 1391-1417:
  https://doi.org/10.1090/S0025-5718-1980-0583518-6
  Supplies related Lucas sequence and pseudoprime theory, not the
  exact four MO-428490 implications.
* J. Brillhart, D. H. Lehmer, J. L. Selfridge,
  "New Primality Criteria and Factorizations of 2^m plus or minus 1",
  Mathematics of Computation 29 (1975), 620-647:
  https://doi.org/10.1090/S0025-5718-1975-0384673-1
  Supplies alternative unconditional N-1/N+1 primality criteria;
  it is not a proof of the MO test implications.

Each CX below is exactly one unresolved large-range branch of the
public theorem. The public p≤31 branch remains handled separately.
-/

namespace OMA.MO428490_CX

open OMA.S_mo_428490

/-- CX1: conjectural Mersenne specialization of the MO-428490 test. -/
axiom CX1_mersenne
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test (-2) 7 3 (p : ℤ) p → (N (-2) p).natAbs.Prime

/-- CX2: conjectural Wagstaff specialization of the MO-428490 test. -/
axiom CX2_wagstaff
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test 2 7 3 (p : ℤ) p → (N 2 p).natAbs.Prime

/-- CX3: conjectural base-3 Wagstaff specialization of the MO-428490 test. -/
axiom CX3_base3_wagstaff
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test 3 52 4 (N 3 p) p → (N 3 p).natAbs.Prime

/-- CX4: conjectural base-3 repunit specialization of the MO-428490 test. -/
axiom CX4_base3_repunit
    (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    test (-3) 52 4 (N (-3) p) p → (N (-3) p).natAbs.Prime

end OMA.MO428490_CX
