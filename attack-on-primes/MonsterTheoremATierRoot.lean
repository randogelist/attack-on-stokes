import MonsterTheoremStraightLine

/-!
# Final concrete source-side root for MONSTER_THEOREM

This module consolidates the exact theorem family already proved in
`MonsterTheorem`, `MonsterTheoremOptimality`, and
`MonsterTheoremStraightLine`.

For an explicitly prime Mersenne modulus and admissible source/target depths,
the package records:

1. exact cardinality of the full source seed fibre;
2. exact cardinality of the target seed fibre;
3. exact polynomial-degree optimality, including an attaining converter;
4. exact multiplication-depth optimality for expression circuits;
5. exact multiplication-count optimality for shared straight-line programs.

The module consumes no generic `FactorExtrema.Monster` gate, free assembly
map, selected-seed premise, or target-equivalent assumption.  Its hypotheses
are precisely the ordinary arithmetic hypotheses of the concrete theorem.

The name `A_TIER_ROOT` identifies the intended final source root.  Prepared
source or a native work pass is not by itself final certification, database
admission, binary publication, or A-Tier promotion.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace ATier

/-- Exact cardinality of the complete source seed fibre. -/
def SourceSeedCardinalityStatement (p : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  (seedSet (ZMod (mersenne p)) (p - 2)).card = 2 ^ (p - 2)

/-- Exact cardinality of the selected target seed fibre. -/
def TargetSeedCardinalityStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  (seedSet (ZMod (mersenne p)) (r - 2)).card = 2 ^ (r - 2)

/-- Exact minimum polynomial degree, including a canonical attaining
full-fibre converter. -/
def PolynomialOptimalityStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  (∀ converter : Optimality.PolynomialConverter p r,
      2 ^ (p - r) ≤ converter.polynomial.natDegree) ∧
    (∃ converter : Optimality.PolynomialConverter p r,
      converter.polynomial.natDegree = 2 ^ (p - r))

/-- Exact minimum multiplication depth for the expression-circuit model,
including the matching repeated-squaring witness. -/
def ExpressionDepthOptimalityStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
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

/-- Exact minimum multiplication count for shared register-based straight-line
programs, including the canonical reused-register trace program. -/
def StraightLineOptimalityStatement (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop :=
  (∀ converter : StraightLine.Converter p r,
      p - r ≤ converter.program.mulCount) ∧
    (∃ converter : StraightLine.Converter p r,
      converter.program.mulCount = p - r)

/-- The complete concrete theorem package selected for final A-Tier review. -/
structure MonsterATierPackage (p r : ℕ)
    [Fact (mersenne p).Prime] : Prop where
  sourceSeedCardinality : SourceSeedCardinalityStatement p
  targetSeedCardinality : TargetSeedCardinalityStatement p r
  polynomialOptimality : PolynomialOptimalityStatement p r
  expressionDepthOptimality : ExpressionDepthOptimalityStatement p r
  straightLineOptimality : StraightLineOptimalityStatement p r

/-- Direct proof of the complete source-fibre cardinality. -/
theorem sourceSeedCardinality_proof {p : ℕ}
    [Fact (mersenne p).Prime] (h3 : 3 ≤ p) :
    SourceSeedCardinalityStatement p := by
  exact mersenne_seedSet_card h3 (by omega : 2 ≤ p) le_rfl

/-- Direct proof of the target-fibre cardinality. -/
theorem targetSeedCardinality_proof {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    TargetSeedCardinalityStatement p r := by
  exact mersenne_seedSet_card h3 hr hrp

/-- Direct proof of exact polynomial-degree optimality. -/
theorem polynomialOptimality_proof {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    PolynomialOptimalityStatement p r := by
  exact Optimality.MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY h3 hr hrp

/-- Direct proof of exact expression-circuit depth optimality. -/
theorem expressionDepthOptimality_proof {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    ExpressionDepthOptimalityStatement p r := by
  exact MONSTER_THEOREM_SHARP h3 hr hrp

/-- Direct proof of exact shared straight-line multiplication-count
optimality. -/
theorem straightLineOptimality_proof {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    StraightLineOptimalityStatement p r := by
  exact StraightLine.MONSTER_THEOREM_STRAIGHT_LINE_OPTIMALITY h3 hr hrp

/-- Final concrete source root.

Every field is discharged by a theorem in the direct Mersenne seed-conversion
chain.  No conditional receiver or independent project axiom is supplied. -/
theorem MONSTER_THEOREM_A_TIER_ROOT {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    MonsterATierPackage p r where
  sourceSeedCardinality := sourceSeedCardinality_proof h3
  targetSeedCardinality := targetSeedCardinality_proof h3 hr hrp
  polynomialOptimality := polynomialOptimality_proof h3 hr hrp
  expressionDepthOptimality := expressionDepthOptimality_proof h3 hr hrp
  straightLineOptimality := straightLineOptimality_proof h3 hr hrp

end ATier
end MonsterTheorem
