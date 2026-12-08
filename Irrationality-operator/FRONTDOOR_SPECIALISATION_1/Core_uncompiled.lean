import Frontdoor.CodingMeasureEdge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac
import Lean.Elab.Tactic.Omega
/-!
Shared carriers for FRONTDOOR_SPECIALISATION_1.
Prepared, uncompiled source. No global research axiom is declared.
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology

namespace NumberTheory.FrontdoorSpecialisation1

open NumberTheory.Frontdoor

/-- One fixed infinite admissible prime family, independent of the digit code. -/
structure PrimeFamily where
  primes : Set ℕ
  infinite : primes.Infinite
  prime_mem : ∀ p ∈ primes, Nat.Prime p
  lower_mem : ∀ p ∈ primes, 11 ≤ p

abbrev PrimeIndex (P : PrimeFamily) := ↥P.primes

/-- The source uses K = 7h; coefficient vectors have degree at most K. -/
abbrev Coeff (h : ℕ) := Fin (7*h+1) → ℚ

def harmonic (k n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range n, 1 / ((r+1 : ℕ) : ℚ)^k

/-- Literal two-variable weight-seven Beukers moment pencil (monomials). -/
def beukersEntry (z : ℝ) (r t : ℕ) : ℝ :=
  if r = t then z - (harmonic 7 r : ℝ)
  else ((harmonic 6 r : ℝ) - (harmonic 6 t : ℝ)) /
    (6 * ((r : ℝ) - (t : ℝ)))

def beukersMatrix (h : ℕ) (z : ℝ) :
    Matrix (Fin (7*h+1)) (Fin (7*h+1)) ℝ :=
  fun i j => beukersEntry z i.val j.val

def zetaSeven : ℝ := (riemannZeta (7 : ℂ)).re

/-- Rational description of x^(2h)(1-x)^h Q, deg Q < 4h,
with the 3h negative-Krein coefficient functionals annihilated.
No positivity theorem is built into this definition. -/
def PositiveKreinRow (h : ℕ) (v : Coeff h) : Prop :=
  (∃ q : Fin (4*h) → ℚ, ∀ r : Fin (7*h+1),
    v r = ∑ i : Fin (4*h), ∑ j : Fin (h+1),
      if r.val = 2*h+i.val+j.val then
        q i * (-1 : ℚ)^j.val * (Nat.choose h j.val : ℚ)
      else 0) ∧
  ∀ m : ℕ, m < h → ∀ k : Fin 3,
    (∑ r : Fin (7*h+1), v r *
      (((Nat.factorial k.val : ℕ) : ℚ) /
          (((r.val+m+1 : ℕ) : ℚ)^(k.val+1)) -
        ((Nat.factorial (5-k.val) : ℕ) : ℚ) /
          (((r.val+m+1 : ℕ) : ℚ)^(6-k.val)))) = 0

def digitCoefficients (b : ℕ) (s : ℝ) (c : DigitCode b s) : ℕ → ℝ :=
  fun j => (codeDigits b s c j : ℝ) / (denom b (j+1) : ℝ)

def deformation (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  1 + ∑' j : ℕ, a j * t^(j+1)

def mass (ν : Measure ℝ) (a : ℕ → ℝ) : ℝ :=
  ∫ t : ℝ, deformation a t ∂ν

def response (ν : Measure ℝ) (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  (∫ t : ℝ, (deformation a t : ℂ) / (z-(t : ℂ)) ∂ν) /
    (mass ν a : ℂ)

def realResponse (ν : Measure ℝ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  (∫ t : ℝ, deformation a t / (z-t) ∂ν) / mass ν a

def responseFamily (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) : PrimeIndex P → ℂ → ℂ :=
  fun p => response (ν p) (digitCoefficients b s c)

/-- A finite real digit block, with all other digits frozen. -/
def replaceBlock {d : ℕ} (a : ℕ → ℝ)
    (J : Fin d → ℕ) (u : Fin d → ℝ) : ℕ → ℝ := by
  classical
  exact fun j => if hj : ∃ i : Fin d, J i = j then u (Classical.choose hj) else a j

def InDigitBox (b : ℕ) (s : ℝ) {d : ℕ}
    (J : Fin d → ℕ) (u : Fin d → ℝ) : Prop :=
  ∀ i, 1 / (denom b (J i+1) : ℝ) ≤ u i ∧
    u i ≤ (alphabet b s (J i) : ℝ) / (denom b (J i+1) : ℝ)

/-- Exact covariance-moment matrix from the digit-variation identity. -/
def covarianceMatrix (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    {d : ℕ} (v : Fin d → PrimeIndex P) (a : ℕ → ℝ)
    (z : ℝ) (J : Fin d → ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (∫ t : ℝ, t^(J j+1) *
    ((z-t)⁻¹-realResponse (ν (v i)) a z) ∂(ν (v i))) /
    mass (ν (v i)) a

/-- Sparse exact rational polynomials: finite rational coefficients on
finite-support natural exponent vectors. This avoids a rational-function
field implementation in the top-level receiver. -/
abbrev QPoly (ι : Type) := (ι →₀ ℕ) →₀ ℚ

def evalQPoly {ι : Type} (Q : QPoly ι) (x : ι → ℂ) : ℂ := by
  classical
  exact ∑ m ∈ Q.support, (Q m : ℂ) * ∏ i ∈ m.support, x i ^ m i

def polyDegree {ι : Type} (Q : QPoly ι) : ℕ := by
  classical
  exact Q.support.sup (fun m => ∑ i ∈ m.support, m i)

/-- Countable finite tests, containing only injective prime tuples,
rational points greater than one, and nonzero scalar polynomials. -/
abbrev ScalarTest (P : PrimeFamily) :=
  Σ d : ℕ, {v : Fin d → PrimeIndex P // Function.Injective v} ×
    {x : ℚ // 1 < x} × {Q : QPoly (Fin d) // Q ≠ 0}

def scalarEval (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (c : DigitCode b s) (T : ScalarTest P) : ℂ :=
  evalQPoly T.2.2.2.1
    (fun i => responseFamily P ν b s c (T.2.1.1 i) (T.2.2.1.1 : ℂ))

def scalarBad (P : PrimeFamily) (ν : PrimeIndex P → Measure ℝ)
    (b : ℕ) (s : ℝ) (T : ScalarTest P) : Set (DigitCode b s) :=
  {c | scalarEval P ν b s c T = 0}

/-- Denominator-cleared algebraic independence over Q(z).
The rational witness z > 1 is stronger than mere nonidentity on the slit
domain. The extra variable none is z; some i denotes the ith function. -/
def FunctionIndependent (P : PrimeFamily) (F : PrimeIndex P → ℂ → ℂ) : Prop :=
  ∀ (d : ℕ) (v : Fin d → PrimeIndex P), Function.Injective v →
    ∀ Q : QPoly (Option (Fin d)), Q ≠ 0 →
      ∃ x : ℚ, 1 < x ∧
        evalQPoly Q (fun
          | none => (x : ℂ)
          | some i => F (v i) (x : ℂ)) ≠ 0

end NumberTheory.FrontdoorSpecialisation1
