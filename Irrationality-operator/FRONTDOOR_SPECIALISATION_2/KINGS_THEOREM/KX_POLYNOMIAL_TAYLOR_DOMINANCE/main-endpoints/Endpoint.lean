import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.NATIVE_PACKAGE.Core_uncompiled
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Set.Countable

/-! Stable KX conditional interface. Detailed proof candidates remain separate.
Source preparation is not a native work pass. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2
open scoped BigOperators

abbrev FullCode (b : ℕ) := FrontdoorCode b 1
abbrev ComplexPolynomial := MvPolynomial DirichletLIndex ℂ

def prefixAgree {b : ℕ} (J : ℕ) (c d : FullCode b) : Prop :=
  ∀ j : ℕ, j < J → c.val j = d.val j

def polynomialReadout {b : ℕ} (P : ComplexPolynomial) (c : FullCode b) : ℂ :=
  MvPolynomial.eval (dirichletLSeries b 1 c) P

def zeroFiber (b : ℕ) (P : ComplexPolynomial) : Set (FullCode b) :=
  {c | polynomialReadout P c = 0}

def regularZeros (b : ℕ) (P : ComplexPolynomial) : Set (FullCode b) :=
  {c | polynomialReadout P c = 0 ∧
    ∃ i : DirichletLIndex, polynomialReadout (MvPolynomial.pderiv i P) c ≠ 0}

/-- Exact new KX03 endpoint, with isolation relative to the whole zero fiber. -/
def KX03 : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (P : ComplexPolynomial) (c : FullCode b),
    c ∈ regularZeros b P →
    ∃ J : ℕ, ∀ d ∈ zeroFiber b P, prefixAgree J c d → d = c

end NumberTheory.FrontdoorSpecialisation2.Kings
