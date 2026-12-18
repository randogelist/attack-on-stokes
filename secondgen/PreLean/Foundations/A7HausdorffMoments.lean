import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

/-!
# A7 — Hausdorff moment determinacy

Moment vanishing is imposed on the actual monomial test functions.
Polynomial density and uniqueness of the representing complex measure
are kept as separate proof obligations.
-/

namespace Secondgen.Foundations.A7

abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)
abbrev TestFunctional := TestSpace →L[ℂ] ℂ

def monomial (n : ℕ) : TestSpace :=
  ⟨fun x => (x : ℂ) ^ n, by fun_prop⟩

def PolynomialSubspace : Submodule ℂ TestSpace :=
  Submodule.span ℂ (Set.range monomial)

def VanishesOnMonomials (L : TestFunctional) : Prop :=
  ∀ n : ℕ, L (monomial n) = 0

def VanishesOnPolynomials (L : TestFunctional) : Prop :=
  ∀ f, f ∈ PolynomialSubspace → L f = 0

def AnnihilatesAllTests (L : TestFunctional) : Prop :=
  ∀ f : TestSpace, L f = 0

/-- Density is the exact Stone-Weierstrass input. -/
def PolynomialDensity : Prop :=
  Dense (PolynomialSubspace : Set TestSpace)

/-- Core continuous-functional implication, conditional on the
polynomial-density theorem. -/
def HausdorffMomentCore (L : TestFunctional) : Prop :=
  PolynomialDensity →
  VanishesOnMonomials L →
  AnnihilatesAllTests L

end Secondgen.Foundations.A7
