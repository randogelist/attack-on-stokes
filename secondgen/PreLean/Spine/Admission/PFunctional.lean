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

/-- The evaluated formal partial derivative in coordinate i. -/
def gradient (p : Poly) (i : Index) : ℂ :=
  evalP (MvPolynomial.pderiv i p)

/-- The finite-coordinate differential P-functional on a declared tangent set. -/
def PFunctional (I : Finset Index) (p : Poly) (h : Index → ℂ) : ℂ :=
  ∑ i ∈ I, gradient p i * h i

@[simp] theorem relation_iff_eval_eq_zero (p : Poly) :
    Relation p ↔ evalP p = 0 := by
  rfl

theorem pFunctional_add (I : Finset Index) (p q : Poly)
    (h : Index → ℂ) :
    PFunctional I (p + q) h =
      PFunctional I p h + PFunctional I q h := by
  simp [PFunctional, gradient, map_add, Finset.sum_add_distrib]

theorem pFunctional_smul (I : Finset Index) (a : ℚ) (p : Poly)
    (h : Index → ℂ) :
    PFunctional I (a • p) h =
      (a : ℂ) * PFunctional I p h := by
  simp [PFunctional, gradient, map_smul, Finset.mul_sum]
  ring

end Secondgen.Admission
