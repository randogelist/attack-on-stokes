import OZDI_asym.NumericalDensity.Matrix
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Presenting a centered value by a matrix with polynomial entries

The common denominator and the matrix numerators are integer polynomials.
The coefficient model is data of the presentation, including its
compatibility with evaluation at the selected base tuple.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.NumericalDensity

abbrev Form (u : ℕ) := MvPolynomial (Fin u) ℤ

def atBase {u : ℕ} (T : Fin u → ℂ) (P : Form u) : ℂ :=
  MvPolynomial.aeval T P

def coeffSum {u : ℕ} (P : Form u) : ℝ :=
  ∑ m ∈ P.support, ‖((P.coeff m : ℤ) : ℂ)‖

def Fits {u : ℕ} (e : ℕ) (H : ℝ) (P : Form u) : Prop :=
  P.totalDegree ≤ e ∧ coeffSum P ≤ H

structure Chart {u : ℕ} (T : Fin u → ℂ) where
  independent : AlgebraicIndependent ℚ T
  model : CoeffModel
  int_eval : ∀ P : Form u, atBase T P ∈ model.integral
  bound_eval : ∀ P : Form u, model.bound (atBase T P) (coeffSum P)

def evalMatrix {u D : ℕ} (T : Fin u → ℂ)
    (A : Matrix (Fin D) (Fin D) (Form u)) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => atBase T (A i j)

/-- These two determinant identities are the consequences used of
multiplication by a nonzero centered value over ℚ(T). -/
structure Pencil {u : ℕ} (T : Fin u → ℂ) (Q : Form u)
    (e D : ℕ) (H : ℝ) (x : ℂ) where
  A : Matrix (Fin D) (Fin D) (Form u)
  fits : ∀ i j, Fits e H (A i j)
  regular : (evalMatrix T A).det ≠ 0
  singular : (evalMatrix T A -
    Matrix.diagonal (fun _ : Fin D => x * atBase T Q)).det = 0

def Pencil.coordinate {u e D : ℕ} {H : ℝ} {T : Fin u → ℂ} {Q : Form u} {x : ℂ}
    (p : Pencil T Q e D H x) (c : Chart T) (hq : atBase T Q ≠ 0) (hf : Fits e H Q) :
    Coordinate c.model D H x where
  A := evalMatrix T p.A
  q := atBase T Q
  q_ne := hq
  q_int := c.int_eval Q
  q_bound := c.model.mono (c.bound_eval Q) hf.2
  entry_int := fun i j => c.int_eval (p.A i j)
  entry_bound := fun i j => c.model.mono (c.bound_eval (p.A i j)) (p.fits i j).2
  regular := p.regular
  singular := p.singular

end Secondgen.Admission.OZDIAsym.NumericalDensity

end
