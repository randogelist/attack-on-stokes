import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

/-- The P-functional is additive in the tangent direction. -/
theorem PFunctional_add_tangent (I : Finset Index) (p : Poly)
    (h₁ h₂ : Index → ℂ) :
    PFunctional I p (fun i => h₁ i + h₂ i) =
      PFunctional I p h₁ + PFunctional I p h₂ := by
  classical
  simp only [PFunctional]
  calc
    (∑ i ∈ I, gradient p i * (h₁ i + h₂ i)) =
        ∑ i ∈ I, (gradient p i * h₁ i + gradient p i * h₂ i) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_add]
    _ = (∑ i ∈ I, gradient p i * h₁ i) +
        (∑ i ∈ I, gradient p i * h₂ i) := by
          rw [Finset.sum_add_distrib]

/-- The P-functional is homogeneous in the tangent direction. -/
theorem PFunctional_smul_tangent (I : Finset Index) (p : Poly)
    (a : ℂ) (h : Index → ℂ) :
    PFunctional I p (fun i => a * h i) =
      a * PFunctional I p h := by
  classical
  simp only [PFunctional]
  calc
    (∑ i ∈ I, gradient p i * (a * h i)) =
        ∑ i ∈ I, a * (gradient p i * h i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = a * ∑ i ∈ I, gradient p i * h i := by
          rw [Finset.mul_sum]

end Secondgen.Admission
