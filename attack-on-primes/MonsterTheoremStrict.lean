import MonsterTheorem

/-!
# Strict concrete capstone for MONSTER_THEOREM

This module packages the concrete Mersenne seed-fibre theorem, the polynomial
conversion lower bound, the arithmetic-circuit depth lower bound, and exact
sharpness.  It deliberately does not import or consume the generic
`FactorExtrema.Monster` receiver.

Every premise below is already an ordinary parameter of the concrete theorem:
a prime Mersenne modulus, the depth inequalities, positive polynomial degree,
and correctness on the full source fibre.  No project research gate, free
assembly map, selected-seed premise, or target-equivalent assumption is added.

Prepared source is not a native work pass, final certification, database
admission, or binary publication.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace Strict

/-- Exact cardinality of every admissible target-depth Mersenne seed fibre. -/
def SeedCardinalityStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  ∀ (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p),
    (seedSet (ZMod (mersenne p)) (r - 2)).card = 2 ^ (r - 2)

/-- The concrete positive-degree polynomial conversion lower bound. -/
def PolynomialLowerBoundStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  ∀ (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (F : (ZMod (mersenne p))[X]),
    0 < F.natDegree →
    (∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (F.eval x) (r - 2) = 0) →
    2 ^ (p - r) ≤ F.natDegree

/-- The corresponding multiplication-depth lower bound for division-free
single-input arithmetic circuits. -/
def CircuitLowerBoundStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  ∀ (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (c : Circuit (ZMod (mersenne p))),
    0 < c.polynomial.natDegree →
    (∀ x : ZMod (mersenne p),
      traceIter x (p - 2) = 0 →
      traceIter (c.polynomial.eval x) (r - 2) = 0) →
    p - r ≤ c.mulDepth

/-- Exact optimality: the universal depth lower bound holds and the repeated
trace iterate attains it. -/
def SharpnessStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  ∀ (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p),
    (∀ c : Circuit (ZMod (mersenne p)),
      0 < c.polynomial.natDegree →
      (∀ x : ZMod (mersenne p),
        traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0) →
      p - r ≤ c.mulDepth) ∧
    (∃ c : Circuit (ZMod (mersenne p)),
      c.mulDepth = p - r ∧
      0 < c.polynomial.natDegree ∧
      ∀ x : ZMod (mersenne p),
        traceIter x (p - 2) = 0 →
        traceIter (c.polynomial.eval x) (r - 2) = 0)

/-- Direct proof of the seed-cardinality component. -/
theorem seedCardinality_proof (p r : ℕ)
    [Fact (mersenne p).Prime] : SeedCardinalityStatement p r := by
  intro h3 hr hrp
  exact mersenne_seedSet_card h3 hr hrp

/-- Direct proof of the polynomial component. -/
theorem polynomialLowerBound_proof (p r : ℕ)
    [Fact (mersenne p).Prime] : PolynomialLowerBoundStatement p r := by
  intro h3 hr hrp F hF hmap
  exact MONSTER_THEOREM h3 hr hrp F hF hmap

/-- Direct proof of the circuit component. -/
theorem circuitLowerBound_proof (p r : ℕ)
    [Fact (mersenne p).Prime] : CircuitLowerBoundStatement p r := by
  intro h3 hr hrp c hF hmap
  exact MONSTER_THEOREM_CIRCUIT h3 hr hrp c hF hmap

/-- Direct proof of exact circuit sharpness. -/
theorem sharpness_proof (p r : ℕ)
    [Fact (mersenne p).Prime] : SharpnessStatement p r := by
  intro h3 hr hrp
  exact MONSTER_THEOREM_SHARP h3 hr hrp

/-- The concrete strict package.  Unlike the generic five-gate receiver, every
field is discharged by an existing theorem in `MonsterTheorem.lean`. -/
structure StrictMonsterPackage (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop where
  seedCardinality : SeedCardinalityStatement p r
  polynomialLowerBound : PolynomialLowerBoundStatement p r
  circuitLowerBound : CircuitLowerBoundStatement p r
  sharpness : SharpnessStatement p r

/-- Root capstone for the complete concrete theorem package. -/
theorem MONSTER_THEOREM_STRICT_CAPSTONE (p r : ℕ)
    [Fact (mersenne p).Prime] : StrictMonsterPackage p r where
  seedCardinality := seedCardinality_proof p r
  polynomialLowerBound := polynomialLowerBound_proof p r
  circuitLowerBound := circuitLowerBound_proof p r
  sharpness := sharpness_proof p r

end Strict
end MonsterTheorem
