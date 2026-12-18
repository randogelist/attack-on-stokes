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
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Star.Pointwise

/-!
# A7 — Hausdorff moment determinacy

Moment vanishing is imposed on the actual monomial test functions.
Polynomial density gives uniqueness for continuous linear functionals.
Identification of a representing complex measure is a separate step.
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

open scoped Pointwise in
/-- The real coordinate is self-adjoint and separates the points of [0,1].
The star algebra it generates lies in the span of the stated monomials. -/
theorem polynomial_density : PolynomialDensity := by
  let t : TestSpace := ⟨fun x => ((x : ℝ) : ℂ), by fun_prop⟩
  let A := StarAlgebra.adjoin ℂ ({t} : Set TestSpace)
  have hs : star t = t := by
    apply ContinuousMap.ext
    intro x
    exact Complex.conj_ofReal (x : ℝ)
  have hspan : A.toSubalgebra.toSubmodule ≤ PolynomialSubspace := by
    dsimp only [A]
    rw [StarAlgebra.adjoin_eq_span, Set.star_singleton, hs, Set.union_self]
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hf
    unfold PolynomialSubspace
    apply Submodule.subset_span
    exact ⟨n, ContinuousMap.ext fun _ => rfl⟩
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨t, StarAlgebra.self_mem_adjoin_singleton ℂ t, rfl⟩, ?_⟩
    intro heq
    exact hxy (Subtype.ext (Complex.ofReal_injective heq))
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hsub : (A : Set TestSpace) ⊆ (PolynomialSubspace : Set TestSpace) := hspan
  intro f
  apply closure_mono hsub
  change f ∈ A.topologicalClosure
  exact StarSubalgebra.eq_top_iff.mp htop f

theorem hausdorff_unique (L : TestFunctional) (h : VanishesOnMonomials L) :
    AnnihilatesAllTests L :=
  hausdorff_core L polynomial_density h

theorem eq_of_moments (L M : TestFunctional) (h : ∀ n, L (monomial n) = M (monomial n)) :
    L = M := by
  refine ContinuousLinearMap.ext_on (s := Set.range monomial) polynomial_density ?_
  rintro _ ⟨n, rfl⟩
  exact h n

end Secondgen.Foundations.A7
