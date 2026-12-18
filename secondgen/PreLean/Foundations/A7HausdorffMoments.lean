import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions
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

noncomputable section

namespace Secondgen.Foundations.A7

abbrev TestSpace := C(Set.Icc (0 : ℝ) 1, ℂ)
abbrev TestFunctional := TestSpace →L[ℂ] ℂ

def monomial (n : ℕ) : TestSpace :=
  ⟨fun x => ((x : ℝ) : ℂ) ^ n, by fun_prop⟩

def PolynomialSubspace : Submodule ℂ TestSpace :=
  Submodule.span ℂ (Set.range monomial)

def VanishesOnMonomials (L : TestFunctional) : Prop :=
  ∀ n : ℕ, L (monomial n) = 0

def VanishesOnPolynomials (L : TestFunctional) : Prop :=
  ∀ f, f ∈ PolynomialSubspace → L f = 0

def AnnihilatesAllTests (L : TestFunctional) : Prop :=
  ∀ f : TestSpace, L f = 0

def PolynomialDensity : Prop :=
  Dense (PolynomialSubspace : Set TestSpace)

def HausdorffMomentCore (L : TestFunctional) : Prop :=
  PolynomialDensity →
  VanishesOnMonomials L →
  AnnihilatesAllTests L

theorem vanishes_span (L : TestFunctional) (h : VanishesOnMonomials L) :
    VanishesOnPolynomials L := by
  have hle : PolynomialSubspace ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact h n
  intro f hf
  exact hle hf

theorem hausdorff_core (L : TestFunctional) : HausdorffMomentCore L := by
  intro hd h f
  have hc : IsClosed {g : TestSpace | L g = 0} :=
    isClosed_eq L.continuous continuous_const
  have hs : (PolynomialSubspace : Set TestSpace) ⊆ {g | L g = 0} :=
    by
      intro g hg
      exact vanishes_span L h g hg
  exact closure_minimal hs hc (hd f)

end Secondgen.Foundations.A7
