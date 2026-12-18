import Mathlib

/-!
# P-admission: finite polynomial relations and the differential P-functional

This module defines the finite-coordinate relation interface. It does not
assert that the relation ideal is zero, nor that the differential functional
separates all admissible tangent directions.
-/

noncomputable section

open scoped BigOperators

namespace Secondgen.Admission

abbrev Index := ℕ × ℕ
abbrev Poly := MvPolynomial Index ℚ

/-- The arithmetic coordinate family targeted by the current odd-zeta spine. -/
def zetaJet (i : Index) : ℂ :=
  iteratedDeriv i.2 riemannZeta (2 * (i.1 : ℂ) + 3)

/-- Polynomial evaluation at the arithmetic coordinate family. -/
def evalP : Poly →ₐ[ℚ] ℂ :=
  MvPolynomial.aeval zetaJet

/-- The exact polynomial relation ideal at the selected arithmetic family. -/
def relationIdeal : Ideal Poly :=
  RingHom.ker evalP.toRingHom

/-- A polynomial is an arithmetic relation precisely when its evaluation is zero. -/
def Relation (p : Poly) : Prop :=
  p ∈ relationIdeal

/-- The finite coordinate set supporting a relation: all formal partial
derivatives outside I vanish. -/
def SupportedOn (I : Finset Index) (p : Poly) : Prop :=
  ∀ i : Index, i ∉ I → MvPolynomial.pderiv i p = 0

/-- A relation restricted to the declared finite coordinate set. -/
def FiniteRelation (I : Finset Index) (p : Poly) : Prop :=
  Relation p ∧ SupportedOn I p

/-- The evaluated formal partial derivative in coordinate i. -/
def gradient (p : Poly) (i : Index) : ℂ :=
  evalP (MvPolynomial.pderiv i p)

/-- The finite-coordinate differential P-functional on a declared tangent set. -/
def PFunctional (I : Finset Index) (p : Poly) (h : Index → ℂ) : ℂ :=
  ∑ i ∈ I, gradient p i * h i

@[simp] theorem relation_iff_eval_eq_zero (p : Poly) :
    Relation p ↔ evalP p = 0 := by
  rfl

end Secondgen.Admission
