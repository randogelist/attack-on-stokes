import LanglandsAssembly.PoissonLelongCore
import LanglandsAssembly.DedekindGrandRHBridge
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.IsolatedZeros

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped BigOperators Topology

namespace MasterPackage.DirichletDedekindFactorizationReadout

open LanglandsAssembly

/-!
# Exact fieldwise Dirichlet product receiver

Independent of the pending Gaussian/Abel spine. Given a literal finite
primitive Dirichlet factorization of the ideal-counting L-series in
Re(s)>1, construct its analytic continuation on the punctured plane and
prove the zero-line statement conditional on primitive Dirichlet GRH.

The classical abelian-over-Q factorization theorem motivates the
factorization input. Its arithmetic construction in Lean is not supplied
here. In particular no factorization of a general nonabelian field into
Dirichlet L-functions over Q is asserted.

This is source-only; native work evidence is outstanding.
-/

structure PrimitiveFactor where
  modulus : ℕ
  nonzero : NeZero modulus
  character : DirichletCharacter ℂ modulus
  primitive : character.IsPrimitive

def PrimitiveFactor.value (A : PrimitiveFactor) : ℂ → ℂ :=
  letI : NeZero A.modulus := A.nonzero
  DirichletCharacter.LFunction A.character

theorem PrimitiveFactor.differentiableOn (A : PrimitiveFactor) :
    DifferentiableOn ℂ A.value ({1}ᶜ : Set ℂ) := by
  letI : NeZero A.modulus := A.nonzero
  intro s hs
  have hs1 : s ≠ 1 := hs
  exact (DirichletCharacter.differentiableAt_LFunction A.character s
    (.inl hs1)).differentiableWithinAt

theorem PrimitiveFactor.nonzero_of_one_le_re (A : PrimitiveFactor)
    (s : ℂ) (hs : 1 ≤ s.re) (hs1 : s ≠ 1) : A.value s ≠ 0 := by
  letI : NeZero A.modulus := A.nonzero
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re
    A.character (.inr hs1) hs

theorem PrimitiveFactor.zero_on_line (A : PrimitiveFactor)
    (h : PoissonLelong.PrimitiveDirichletGRH)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : A.value s = 0) : s.re = (1 : ℝ) / 2 := by
  letI : NeZero A.modulus := A.nonzero
  exact h A.modulus A.character A.primitive s hs0 hs1 hz

/-- Literal factorization data for the actual ideal-counting L-series,
not a zero predicate chosen to make the receiving statement true. -/
structure FieldFactorization (K : Type) [Field K] [NumberField K] where
  count : ℕ
  factors : Fin count → PrimitiveFactor
  euler_identity : ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta K s = ∏ i : Fin count, (factors i).value s

def FieldFactorization.continuation {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) (s : ℂ) : ℂ :=
  ∏ i : Fin P.count, (P.factors i).value s

theorem FieldFactorization.holomorphic {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) :
    DifferentiableOn ℂ P.continuation ({1}ᶜ : Set ℂ) := by
  unfold FieldFactorization.continuation
  exact DifferentiableOn.fun_finsetProd
    (fun i _ => (P.factors i).differentiableOn)

theorem FieldFactorization.euler_agreement {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) (s : ℂ) (hs : 1 < s.re) :
    P.continuation s = NumberField.dedekindZeta K s :=
  (P.euler_identity s hs).symm

/-- Every off-line zero of the finite factorization has an actual
primitive Dirichlet factor zero at exactly the same point. -/
theorem FIELD_ZERO_HAS_PRIMITIVE_FACTOR
    {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) (s : ℂ) (hz : P.continuation s = 0) :
    ∃ i : Fin P.count, (P.factors i).value s = 0 := by
  classical
  by_contra hn
  have hne : ∀ i : Fin P.count, (P.factors i).value s ≠ 0 :=
    fun i hi => hn ⟨i, hi⟩
  exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)) hz

/-- Same fieldwise endpoint shape as the native Dedekind continuation
receiver. The pole s=1 is excluded, not evaluated as a junk value. -/
theorem FIELDWISE_DEDEKIND_RH_OF_DIRICHLET_FACTORIZATION
    {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) (h : PoissonLelong.PrimitiveDirichletGRH) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f ({1}ᶜ : Set ℂ) ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s ≠ 1 → f s = 0 → s.re = 1 / 2 := by
  refine ⟨P.continuation, P.holomorphic, P.euler_agreement, ?_⟩
  intro s hs0 hs1 hz
  obtain ⟨i, hi⟩ := FIELD_ZERO_HAS_PRIMITIVE_FACTOR P s hz
  have hslt : s.re < 1 := by
    by_contra hn
    exact (P.factors i).nonzero_of_one_le_re s (le_of_not_gt hn) hs1 hi
  exact (P.factors i).zero_on_line h s hs0 hslt hi

/-- Fieldwise project representation using the explicit product
continuation, independently of any hypothesis asserting its zeros. -/
def FieldFactorization.asDedekindFamily
    {K : Type} [Field K] [NumberField K] (P : FieldFactorization K) :
    DedekindFamily where
  Field := Unit
  nontrivialZero := fun _ s => 0 < s.re ∧ s.re < 1 ∧ P.continuation s = 0

theorem DEDEKIND_RH_OF_DIRICHLET_FACTORIZATION
    {K : Type} [Field K] [NumberField K]
    (P : FieldFactorization K) (h : PoissonLelong.PrimitiveDirichletGRH) :
    DEDEKIND_RH P.asDedekindFamily := by
  intro _ s hs
  change 0 < s.re ∧ s.re < 1 ∧ P.continuation s = 0 at hs
  obtain ⟨i, hi⟩ := FIELD_ZERO_HAS_PRIMITIVE_FACTOR P s hs.2.2
  exact (P.factors i).zero_on_line h s hs.1 hs.2.1 hi

end MasterPackage.DirichletDedekindFactorizationReadout

#print axioms MasterPackage.DirichletDedekindFactorizationReadout.FIELDWISE_DEDEKIND_RH_OF_DIRICHLET_FACTORIZATION
#print axioms MasterPackage.DirichletDedekindFactorizationReadout.DEDEKIND_RH_OF_DIRICHLET_FACTORIZATION
