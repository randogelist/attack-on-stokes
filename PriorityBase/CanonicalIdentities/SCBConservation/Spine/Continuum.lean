import SCBConservation.Spine.Syntax

/-!
# Continuum sentences in the pure language of set theory

The natural numbers below are variable indices in the syntax. In particular
the object denoted by variable 0 is required internally to be the least
inductive set. No semantic cardinal, function or power-set symbols occur.

Variables 0, 1, 2, 3 stand for ω, X, the power set and a candidate middle
set. The graph formulas bind 4–11, the subset and power-set formulas bind
12–13, and the inductive-set formulas bind 14–18. Helpers use only the
arguments indicated at their call sites, so no renaming convention is needed.
-/

set_option autoImplicit false

namespace SCBConservation
namespace CardinalFormula

/-- Kuratowski pair z = {{x}, {x,y}} by its members, also when x = y.
The input indices z, x and y are below 10. -/
private def orderedPair (z x y : ℕ) : F :=
  F.all 10 (F.bi (F.mem 10 z)
    (F.disj
      (F.all 11 (F.bi (F.mem 11 10) (F.eqv 11 x)))
      (F.all 11 (F.bi (F.mem 11 10)
        (F.disj (F.eqv 11 x) (F.eqv 11 y))))))

/-- The ordered pair belongs to the graph in variable 4. -/
private def relates (x y : ℕ) : F :=
  F.ex 9 (F.conj (F.mem 9 4) (orderedPair 9 x y))

/-- Every member of the graph is a pair from the specified product. -/
private def typedGraph (a b : ℕ) : F :=
  F.all 9 (F.imp (F.mem 9 4)
    (F.ex 5 (F.conj (F.mem 5 a)
      (F.ex 6 (F.conj (F.mem 6 b) (orderedPair 9 5 6))))))

private def totalOn (a b : ℕ) : F :=
  F.all 5 (F.imp (F.mem 5 a)
    (F.ex 6 (F.conj (F.mem 6 b) (relates 5 6))))

/-- Equal inputs force equal outputs, and equal outputs force equal inputs. -/
private def functionalAndInjective : F :=
  F.all 5 (F.all 6 (F.all 7 (F.all 8
    (F.imp (F.conj (relates 5 6) (relates 7 8))
      (F.bi (F.eqv 5 7) (F.eqv 6 8))))))

private def onto (a b : ℕ) : F :=
  F.all 6 (F.imp (F.mem 6 b)
    (F.ex 5 (F.conj (F.mem 5 a) (relates 5 6))))

private def injectionGraph (a b : ℕ) : F :=
  F.conj (typedGraph a b) (F.conj (totalOn a b) functionalAndInjective)

/-- Cardinal comparison for variables a,b below 4. -/
def injects (a b : ℕ) : F :=
  F.ex 4 (injectionGraph a b)

/-- Equinumerosity via one graph with all the indicated properties. -/
def equinumerous (a b : ℕ) : F :=
  F.ex 4 (F.conj (injectionGraph a b) (onto a b))

private def subsetOf (a b : ℕ) : F :=
  F.all 13 (F.imp (F.mem 13 a) (F.mem 13 b))

private def powerOf (p x : ℕ) : F :=
  F.all 12 (F.bi (F.mem 12 p) (subsetOf 12 x))

/-- For x indexed by 0 or 1, every cardinal in the closed interval
from |x| to |𝒫(x)| is an endpoint. Variable 2 witnesses the power set. -/
def noIntermediate (x : ℕ) : F :=
  F.ex 2 (F.conj (powerOf 2 x)
    (F.all 3 (F.imp (F.conj (injects x 3) (injects 3 2))
      (F.disj (equinumerous x 3) (equinumerous 3 2)))))

private def emptyAt (e : ℕ) : F :=
  F.all 18 (F.neg (F.mem 18 e))

/-- y = x ∪ {x}. -/
private def successorAt (x y : ℕ) : F :=
  F.all 18 (F.bi (F.mem 18 y) (F.disj (F.mem 18 x) (F.eqv 18 x)))

private def inductiveSet (i : ℕ) : F :=
  F.conj
    (F.ex 15 (F.conj (F.mem 15 i) (emptyAt 15)))
    (F.all 16 (F.imp (F.mem 16 i)
      (F.ex 17 (F.conj (F.mem 17 i) (successorAt 16 17)))))

/-- The least inductive set, in variable 0. -/
def omegaAtZero : F :=
  F.conj (inductiveSet 0)
    (F.all 14 (F.imp (inductiveSet 14) (subsetOf 0 14)))

end CardinalFormula

open CardinalFormula

/-- CH in the no-intermediate-cardinality form at the internal ω. -/
def CH : F :=
  F.ex 0 (F.conj omegaAtZero (noIntermediate 0))

/-- GCH for all infinite sets. In ZFC, X is infinite precisely when
there is an injection from ω into X. -/
def GCH : F :=
  F.ex 0 (F.conj omegaAtZero
    (F.all 1 (F.imp (injects 0 1) (noIntermediate 1))))

end SCBConservation
