import MasterPackage.DirichletDedekindFactorizationReadout_uncompiled
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace MasterPackage.AbelianDedekindLocalEuler

open LanglandsAssembly
open MasterPackage.DirichletDedekindFactorizationReadout

/-!
# Primewise abelian Dedekind factorization

Source-only candidate. The finite roots-of-unity product and the global
Euler-product assembly are proved separately. The actual field arithmetic
is isolated in a splitting readout: the residue-degree/prime-count data,
character evaluation fibers including ramified zero values, and the
ideal-counting Euler product. None is inferred from RH.

For a finite abelian number field K/Q, the classical realization uses
Kronecker-Weber, inertia, and Frobenius on the quotient by inertia.
See MIT 18.785 (2021), lecture 19, Theorem 19.15, and lecture 20.
The present module does not construct that number-field realization.
-/

theorem ROOT_PHASE_PRODUCT (f : ℕ) (hf : 0 < f)
    (ζ x : ℂ) (hζ : IsPrimitiveRoot ζ f) :
    (∏ j : Fin f, (1 - ζ ^ (j : ℕ) * x)) = 1 - x ^ f := by
  have hp := X_pow_sub_C_eq_prod hζ hf (rfl : x ^ f = x ^ f)
  have he := congrArg (Polynomial.eval (1 : ℂ)) hp
  rw [Fin.prod_univ_eq_prod_range]
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_prod, one_pow] using he.symm

/-- At a prime, the nonzero character phases have exactly g copies of
each f-th root of unity; the remaining entries are ramified zero values.
The equivalence is a literal multiplicity readout, not an Euler identity. -/
structure LocalPhaseDistribution (d : ℕ) (α : Fin d → ℂ) where
  residueDegree : ℕ
  degree_pos : 0 < residueDegree
  primeCount : ℕ
  count_pos : 0 < primeCount
  zeroCount : ℕ
  root : ℂ
  primitive_root : IsPrimitiveRoot root residueDegree
  index : Fin d ≃
    (Fin primeCount × Fin residueDegree) ⊕ Fin zeroCount
  readout : ∀ i : Fin d, α i =
    Sum.elim (fun j : Fin primeCount × Fin residueDegree =>
      root ^ (j.2 : ℕ)) (fun _ : Fin zeroCount => 0) (index i)

/-- The finite local denominator is exactly the expected Dedekind
denominator, including ramified characters. -/
theorem LOCAL_PHASE_PRODUCT
    (d : ℕ) (α : Fin d → ℂ) (P : LocalPhaseDistribution d α)
    (x : ℂ) :
    (∏ i : Fin d, (1 - α i * x)) =
      (1 - x ^ P.residueDegree) ^ P.primeCount := by
  classical
  calc
    _ = ∏ j : (Fin P.primeCount × Fin P.residueDegree) ⊕ Fin P.zeroCount,
        (1 - Sum.elim (fun k : Fin P.primeCount × Fin P.residueDegree =>
          P.root ^ (k.2 : ℕ)) (fun _ : Fin P.zeroCount => 0) j * x) := by
      apply Fintype.prod_equiv P.index
      intro i
      rw [P.readout i]
    _ = ∏ j : Fin P.primeCount × Fin P.residueDegree,
        (1 - P.root ^ (j.2 : ℕ) * x) := by
      rw [Fintype.prod_sum_type]
      simp
    _ = ∏ _j : Fin P.primeCount, ∏ k : Fin P.residueDegree,
        (1 - P.root ^ (k : ℕ) * x) := by
      rw [Fintype.prod_prod_type]
    _ = _ := by
      simp only [ROOT_PHASE_PRODUCT P.residueDegree P.degree_pos
        P.root x P.primitive_root, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]

theorem LOCAL_EULER_FACTOR
    (d : ℕ) (α : Fin d → ℂ) (P : LocalPhaseDistribution d α)
    (x : ℂ) :
    (∏ i : Fin d, (1 - α i * x)⁻¹) =
      ((1 - x ^ P.residueDegree) ^ P.primeCount)⁻¹ := by
  rw [← Finset.prod_inv_distrib, LOCAL_PHASE_PRODUCT d α P]

def PrimitiveFactor.phase (A : PrimitiveFactor) (p : ℕ) : ℂ :=
  A.character (p : ZMod A.modulus)

theorem primitiveFactor_euler_limit (A : PrimitiveFactor)
    (s : ℂ) (hs : 1 < s.re) :
    Tendsto (fun n : ℕ =>
      ∏ p ∈ Nat.primesBelow n, (1 - A.phase p * (p : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (A.value s)) := by
  letI : NeZero A.modulus := A.nonzero
  unfold PrimitiveFactor.value
  rw [DirichletCharacter.LFunction_eq_LSeries A.character hs]
  exact DirichletCharacter.LSeries_eulerProduct A.character hs

private theorem finite_product_limit
    {I : Type*} (S : Finset I) (F : ℕ → I → ℂ) (G : I → ℂ)
    (h : ∀ i ∈ S, Tendsto (fun n => F n i) atTop (𝓝 (G i))) :
    Tendsto (fun n => ∏ i ∈ S, F n i) atTop (𝓝 (∏ i ∈ S, G i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | @insert a S ha ih =>
    have h₁ := h a (Finset.mem_insert_self _ _)
    have h₂ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.prod_insert ha] using h₁.mul h₂

/-- Exact arithmetic readout of one field. The character factors and
their local distribution are chosen once. The limit must be the genuine
ideal-counting zeta, not a definition by the product of the L-functions. -/
structure FieldEulerSplittingReadout (K : Type) [Field K] [NumberField K] where
  count : ℕ
  factors : Fin count → PrimitiveFactor
  residueDegree : ℕ → ℕ
  primeCount : ℕ → ℕ
  localData : ∀ p : ℕ, p.Prime →
    LocalPhaseDistribution count (fun i => (factors i).phase p)
  degree_eq : ∀ p (hp : p.Prime), (localData p hp).residueDegree = residueDegree p
  count_eq : ∀ p (hp : p.Prime), (localData p hp).primeCount = primeCount p
  idealEulerLimit : ∀ s : ℂ, 1 < s.re →
    Tendsto (fun n : ℕ =>
      ∏ p ∈ Nat.primesBelow n,
        ((1 - ((p : ℂ) ^ (-s)) ^ residueDegree p) ^ primeCount p)⁻¹)
      atTop (𝓝 (NumberField.dedekindZeta K s))

/-- Global assembly only uses the local readout at rational primes. -/
theorem FIELD_EULER_PRODUCT_ASSEMBLY
    {K : Type} [Field K] [NumberField K]
    (P : FieldEulerSplittingReadout K) (s : ℂ) (hs : 1 < s.re) :
    NumberField.dedekindZeta K s =
      ∏ i : Fin P.count, (P.factors i).value s := by
  let G : ℕ → Fin P.count → ℂ := fun n i =>
    ∏ p ∈ Nat.primesBelow n,
      (1 - (P.factors i).phase p * (p : ℂ) ^ (-s))⁻¹
  have hG := finite_product_limit Finset.univ G
    (fun i => (P.factors i).value s)
    (fun i _ => primitiveFactor_euler_limit (P.factors i) s hs)
  have he (n : ℕ) : (∏ i : Fin P.count, G n i) =
      ∏ p ∈ Nat.primesBelow n,
        ((1 - ((p : ℂ) ^ (-s)) ^ P.residueDegree p) ^
          P.primeCount p)⁻¹ := by
    unfold G
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p hp
    have hprime := (Nat.mem_primesBelow.mp hp).2
    have hl := LOCAL_EULER_FACTOR P.count (fun i => (P.factors i).phase p)
      (P.localData p hprime) ((p : ℂ) ^ (-s))
    rw [P.degree_eq p hprime, P.count_eq p hprime] at hl
    exact hl
  simp_rw [he] at hG
  exact tendsto_nhds_unique (P.idealEulerLimit s hs) hG

def FieldEulerSplittingReadout.toFactorization
    {K : Type} [Field K] [NumberField K]
    (P : FieldEulerSplittingReadout K) : FieldFactorization K where
  count := P.count
  factors := P.factors
  euler_identity := FIELD_EULER_PRODUCT_ASSEMBLY P

theorem DEDEKIND_RH_OF_LOCAL_EULER_SPLITTING
    {K : Type} [Field K] [NumberField K]
    (P : FieldEulerSplittingReadout K)
    (h : PoissonLelong.PrimitiveDirichletGRH) :
    DEDEKIND_RH P.toFactorization.asDedekindFamily :=
  DEDEKIND_RH_OF_DIRICHLET_FACTORIZATION P.toFactorization h

end MasterPackage.AbelianDedekindLocalEuler

#print axioms MasterPackage.AbelianDedekindLocalEuler.ROOT_PHASE_PRODUCT
#print axioms MasterPackage.AbelianDedekindLocalEuler.LOCAL_EULER_FACTOR
#print axioms MasterPackage.AbelianDedekindLocalEuler.FIELD_EULER_PRODUCT_ASSEMBLY
#print axioms MasterPackage.AbelianDedekindLocalEuler.DEDEKIND_RH_OF_LOCAL_EULER_SPLITTING
