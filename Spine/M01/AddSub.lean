/-! Additive identities for the heat decomposition and the quadratic Stokes graph. -/

namespace AttackOnStokes

/-- The additive group laws used by the Stokes identities, with subtraction expressed via negation. -/
structure AddSubLaws (V : Type u) [Add V] [Sub V] [Neg V] [OfNat V 0] : Prop where
  assoc : ∀ x y z : V, (x + y) + z = x + (y + z)
  comm : ∀ x y : V, x + y = y + x
  addZero : ∀ x : V, x + 0 = x
  negAdd : ∀ x : V, -x + x = 0
  subNeg : ∀ x y : V, x - y = x + -y

namespace AddSubLaws

variable {V : Type u} [Add V] [Sub V] [Neg V] [OfNat V 0] (L : AddSubLaws V)
include L

theorem subtract_self (x : V) : x - x = 0 := by
  rw [L.subNeg, L.comm, L.negAdd]

private theorem addBack (x a : V) : (x - a) + a = x := by
  rw [L.subNeg, L.assoc, L.negAdd, L.addZero]

private theorem subtractBack (x a : V) : (x + a) - a = x := by
  rw [L.subNeg, L.assoc, L.comm a (-a), L.negAdd, L.addZero]

theorem split (x a : V) : x = a + (x - a) :=
  ((L.comm a (x - a)).trans (L.addBack x a)).symm

theorem recover (a w : V) : w = (a + w) - a :=
  (L.subtractBack w a).symm.trans (congrArg (· - a) (L.comm w a))

private theorem cancel {x y : V} (t : V) (h : x + t = y + t) : x = y :=
  (L.subtractBack x t).symm.trans ((congrArg (· - t) h).trans (L.subtractBack y t))

private theorem subtract_sum (x a b : V) : x - (a + b) = (x - a) - b := by
  apply L.cancel (a + b)
  calc
    (x - (a + b)) + (a + b) = x := L.addBack _ _
    _ = (x - a) + a := (L.addBack _ _).symm
    _ = (((x - a) - b) + b) + a := congrArg (· + a) (L.addBack _ _).symm
    _ = ((x - a) - b) + (b + a) := L.assoc _ _ _
    _ = ((x - a) - b) + (a + b) := congrArg (((x - a) - b) + ·) (L.comm b a)

private theorem subtract_pair (x y a b : V) : (x + y) - (a + b) = (x - a) + (y - b) := by
  apply L.cancel (a + b)
  calc
    ((x + y) - (a + b)) + (a + b) = x + y := L.addBack _ _
    _ = ((x - a) + a) + ((y - b) + b) := by rw [L.addBack, L.addBack]
    _ = (x - a) + ((a + (y - b)) + b) := by rw [L.assoc (x - a), L.assoc a]
    _ = (x - a) + (((y - b) + a) + b) := by rw [L.comm a (y - b)]
    _ = ((x - a) + (y - b)) + (a + b) := by rw [L.assoc (y - b), L.assoc (x - a)]

/-- Collect the mixed terms of a bilinear expansion before subtracting the pure remainder. -/
theorem quadratic_remainder (v h vv vh hv hh : V) :
    (v + h) - ((vv + vh) + (hv + hh)) = ((v - vv) + (h - (vh + hv))) - hh := by
  rw [← L.assoc (vv + vh), L.assoc vv vh hv, L.subtract_sum, L.subtract_pair]

end AddSubLaws
end AttackOnStokes
