import MonsterTheorem

/-!
# Exact polynomial optimality for MONSTER_THEOREM

The base theorem proves a degree lower bound for every positive-degree
polynomial that converts the complete depth-`p` Mersenne seed fibre into the
depth-`r` fibre.  This file packages that correctness condition as a concrete
converter object and supplies the canonical trace-iterate converter attaining
the lower bound exactly.

No new arithmetic hypothesis, research gate, selected-seed premise, free
assembly map, or target-equivalent assumption is introduced.  The only inputs
are the ordinary hypotheses already present in `MonsterTheorem.MONSTER_THEOREM`.

Prepared source is not a native work pass, final certification, database
admission, or binary publication.
-/

set_option autoImplicit false
noncomputable section

open Polynomial

namespace MonsterTheorem
namespace Optimality

/-- A positive-degree polynomial converter acting correctly on the complete
source seed fibre. -/
structure PolynomialConverter (p r : ℕ)
    [Fact (mersenne p).Prime] where
  polynomial : (ZMod (mersenne p))[X]
  positiveDegree : 0 < polynomial.natDegree
  mapsFullFibre : ∀ x : ZMod (mersenne p),
    traceIter x (p - 2) = 0 →
    traceIter (polynomial.eval x) (r - 2) = 0

/-- Every valid full-fibre polynomial converter satisfies the concrete Monster
degree lower bound. -/
theorem polynomialConverter_degree_lower {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p)
    (converter : PolynomialConverter p r) :
    2 ^ (p - r) ≤ converter.polynomial.natDegree :=
  MONSTER_THEOREM h3 hr hrp converter.polynomial
    converter.positiveDegree converter.mapsFullFibre

/-- The canonical converter is the `(p-r)`-fold trace iterate. -/
def canonicalPolynomialConverter {p r : ℕ}
    [Fact (mersenne p).Prime]
    (hr : 2 ≤ r) (hrp : r ≤ p) :
    PolynomialConverter p r where
  polynomial := traceIter (X : (ZMod (mersenne p))[X]) (p - r)
  positiveDegree := by
    rw [degree_seedPolynomial]
    positivity
  mapsFullFibre := by
    intro x hx
    rw [eval_traceIter, Polynomial.eval_X, ← traceIter_add,
      show p - r + (r - 2) = p - 2 by omega]
    exact hx

/-- The canonical converter has exactly the predicted minimum degree. -/
theorem canonicalPolynomialConverter_degree {p r : ℕ}
    [Fact (mersenne p).Prime]
    (hr : 2 ≤ r) (hrp : r ≤ p) :
    (canonicalPolynomialConverter hr hrp).polynomial.natDegree =
      2 ^ (p - r) := by
  change (traceIter (X : (ZMod (mersenne p))[X]) (p - r)).natDegree =
    2 ^ (p - r)
  exact degree_seedPolynomial (K := ZMod (mersenne p)) (p - r)

/-- Exact polynomial optimality: every universal full-fibre converter has
at least degree `2^(p-r)`, and the canonical trace iterate attains that degree.

This statement makes non-vacuity and sharpness explicit at the polynomial
level, before passing to the arithmetic-circuit model. -/
theorem MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    (∀ converter : PolynomialConverter p r,
      2 ^ (p - r) ≤ converter.polynomial.natDegree) ∧
    (∃ converter : PolynomialConverter p r,
      converter.polynomial.natDegree = 2 ^ (p - r)) := by
  constructor
  · intro converter
    exact polynomialConverter_degree_lower h3 hr hrp converter
  · refine ⟨canonicalPolynomialConverter hr hrp, ?_⟩
    exact canonicalPolynomialConverter_degree hr hrp

/-- Final concrete promotion root: exact polynomial optimality together with
exact arithmetic-circuit sharpness.

The first component supplies a minimum-degree polynomial converter.  The
second component is the existing minimum multiplication-depth theorem and its
matching repeated-squaring witness. -/
theorem MONSTER_THEOREM_PROMOTION_ROOT {p r : ℕ}
    [Fact (mersenne p).Prime]
    (h3 : 3 ≤ p) (hr : 2 ≤ r) (hrp : r ≤ p) :
    ((∀ converter : PolynomialConverter p r,
        2 ^ (p - r) ≤ converter.polynomial.natDegree) ∧
      (∃ converter : PolynomialConverter p r,
        converter.polynomial.natDegree = 2 ^ (p - r))) ∧
    ((∀ c : Circuit (ZMod (mersenne p)),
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
          traceIter (c.polynomial.eval x) (r - 2) = 0)) := by
  exact ⟨MONSTER_THEOREM_POLYNOMIAL_OPTIMALITY h3 hr hrp,
    MONSTER_THEOREM_SHARP h3 hr hrp⟩

end Optimality
end MonsterTheorem
