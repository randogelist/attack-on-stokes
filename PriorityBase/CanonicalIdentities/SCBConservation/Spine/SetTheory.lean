import SCBConservation.Spine.Syntax

/-!
# ZFC in the first-order language of membership

Variables are natural-number names. Equality is logical. The only other
atomic relation is membership. The finitely many fixed axioms are closed
formulas. Scheme instances may be open in parameters, with the convention
that a theory axiom holds under every assignment of its free variables.
No predicate variables or second-order quantifiers enter the object language.
-/

namespace SCBConservation
namespace ZFAxioms

/-- Two sets with exactly the same members are equal. -/
def extensionality : F :=
  F.all 0 (F.all 1 (F.imp
    (F.all 2 (F.bi (F.mem 2 0) (F.mem 2 1)))
    (F.eqv 0 1)))

def emptySet : F :=
  F.ex 0 (F.neg (F.ex 1 (F.mem 1 0)))

def pairing : F :=
  F.all 0 (F.all 1 (F.ex 2 (F.all 3
    (F.bi (F.mem 3 2) (F.disj (F.eqv 3 0) (F.eqv 3 1))))))

def unionSet : F :=
  F.all 0 (F.ex 1 (F.all 2
    (F.bi (F.mem 2 1) (F.ex 3 (F.conj (F.mem 3 0) (F.mem 2 3))))))

def powerSet : F :=
  F.all 0 (F.ex 1 (F.all 2
    (F.bi (F.mem 2 1) (F.all 3 (F.imp (F.mem 3 2) (F.mem 3 0))))))

/-- The inductive set is 0. Its empty member is 1. For a member 2,
the member 3 has exactly the members of 2 together with 2 itself. -/
def infinity : F :=
  F.ex 0 (F.conj
    (F.ex 1 (F.conj (F.mem 1 0) (F.neg (F.ex 4 (F.mem 4 1)))))
    (F.all 2 (F.imp (F.mem 2 0)
      (F.ex 3 (F.conj (F.mem 3 0)
        (F.all 4 (F.bi (F.mem 4 3) (F.disj (F.mem 4 2) (F.eqv 4 2)))))))))

def foundation : F :=
  F.all 0 (F.imp
    (F.ex 1 (F.mem 1 0))
    (F.ex 1 (F.conj (F.mem 1 0)
      (F.neg (F.ex 2 (F.conj (F.mem 2 0) (F.mem 2 1)))))))

/-- The family 0 consists of nonempty sets. -/
def inhabitedMembers : F :=
  F.all 1 (F.imp (F.mem 1 0) (F.ex 2 (F.mem 2 1)))

/-- Members of 0 with a common element must coincide. -/
def disjointFamily : F :=
  F.all 1 (F.all 2 (F.imp
    (F.conj (F.mem 1 0) (F.mem 2 0))
    (F.imp (F.ex 3 (F.conj (F.mem 3 1) (F.mem 3 2))) (F.eqv 1 2))))

/-- There exists a set 1 meeting each member 2 of 0 in precisely one
element 3. Elements of 1 outside the union of 0 are immaterial. -/
def hasTransversal : F :=
  F.ex 1 (F.all 2 (F.imp (F.mem 2 0)
    (F.ex 3 (F.conj
      (F.conj (F.mem 3 2) (F.mem 3 1))
      (F.all 4 (F.imp (F.conj (F.mem 4 2) (F.mem 4 1)) (F.eqv 4 3)))))))

/-- Choice in its disjoint-family form. Over ZF this gives ordinary
choice by tagging each element of a member with its parent set. -/
def choice : F :=
  F.all 0 (F.imp (F.conj inhabitedMembers disjointFamily) hasTransversal)

/-- The domain a and candidate x are intentional binders in p.
All other free names are parameters. The result name b is fresh. -/
def sepOK (a b x : ℕ) (p : F) : Prop :=
  a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ ¬ F.free b p

def separation (a b x : ℕ) (p : F) : F :=
  F.all a (F.ex b (F.all x (F.bi (F.mem x b) (F.conj (F.mem x a) p))))

/-- The five distinguished names are pairwise distinct. In p the
only intentionally bound free names are a (domain), x (argument) and
y (value). Both b (image set) and z (uniqueness witness) are fresh.
Bound occurrences in p remain under their existing binders. -/
def replOK (a b x y z : ℕ) (p : F) : Prop :=
  sepOK a b x p ∧
  a ≠ y ∧ b ≠ y ∧ x ≠ y ∧
  a ≠ z ∧ b ≠ z ∧ x ≠ z ∧ y ≠ z ∧ ¬ F.free z p

/-- Total functionality on a, expressed by a singleton fiber.
Using z avoids any substitution of names inside p. -/
def functionalOn (a x y z : ℕ) (p : F) : F :=
  F.all x (F.imp (F.mem x a) (F.ex z (F.all y (F.bi p (F.eqv y z)))))

/-- The conclusion specifies the exact image of a. -/
def replacement (a b x y z : ℕ) (p : F) : F :=
  F.all a (F.imp (functionalOn a x y z p)
    (F.ex b (F.all y (F.bi (F.mem y b) (F.ex x (F.conj (F.mem x a) p))))))

end ZFAxioms

/-- The nonlogical axioms, including every admissible instance of
both parameter schemes. The constructor arguments are metasyntactic. -/
inductive ZFC : F → Prop where
  | extensionality : ZFC ZFAxioms.extensionality
  | emptySet : ZFC ZFAxioms.emptySet
  | pairing : ZFC ZFAxioms.pairing
  | unionSet : ZFC ZFAxioms.unionSet
  | powerSet : ZFC ZFAxioms.powerSet
  | infinity : ZFC ZFAxioms.infinity
  | foundation : ZFC ZFAxioms.foundation
  | choice : ZFC ZFAxioms.choice
  | separation (a b x : ℕ) (p : F) (ok : ZFAxioms.sepOK a b x p) :
      ZFC (ZFAxioms.separation a b x p)
  | replacement (a b x y z : ℕ) (p : F) (ok : ZFAxioms.replOK a b x y z p) :
      ZFC (ZFAxioms.replacement a b x y z p)

end SCBConservation
