import TheEndOfRH.RHOnlyStatements
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

open scoped BigOperators

/-- Literal all-field coverage, including existence of continuation and
zero readout for every genuine analytic continuation. -/
structure DedekindAllFieldCoverage (D : DedekindFamily) : Prop where
  continuation : ∀ (K : Type) [Field K] [NumberField K],
    Nonempty (DedekindContinuation K)
  zero_cover : ∀ (K : Type) [Field K] [NumberField K]
      (f : DedekindContinuation K) (ρ : ℂ),
    InCriticalStrip ρ → f.value ρ = 0 →
      ∃ L : D.Field, D.nontrivialZero L ρ

/-- Class-field product data. Every finite-order Hecke factor occurs in
a genuine Dedekind product. The analytic value equality is an explicit
provider, not the conclusion of an RH implication. -/
structure FiniteHeckeDedekindProduct (D : DedekindFamily) (H : StripLFamily) where
  extension : H.Object → D.Field
  dedekindValue : D.Field → ℂ → ℂ
  count : H.Object → ℕ
  factor : (L : H.Object) → Fin (count L) → H.Object
  contains : ∀ L, ∃ i, factor L i = L
  product_identity : ∀ L ρ, InCriticalStrip ρ →
    dedekindValue (extension L) ρ = ∏ i : Fin (count L), H.value (factor L i) ρ
  zero_readout : ∀ L ρ, InCriticalStrip ρ → dedekindValue L ρ = 0 →
    D.nontrivialZero L ρ

/-- Brauer induction in its signed local-order normal form.
Actual meromorphic order realization, induction and class field theory
must supply these data for the intended complete family. -/
structure BrauerOrderSupply (H : StripLFamily) (A : ArtinOrderFamily) where
  heckeOrder : H.Object → ℂ → ℤ
  order_readout : ∀ L ρ, InCriticalStrip ρ → heckeOrder L ρ ≠ 0 →
    H.value L ρ = 0
  count : A.Object → ℕ
  factor : (L : A.Object) → Fin (count L) → H.Object
  exponent : (L : A.Object) → Fin (count L) → ℤ
  signed_identity : ∀ L ρ, InCriticalStrip ρ →
    A.signedOrder L ρ =
      ∑ i : Fin (count L), exponent L i * heckeOrder (factor L i) ρ

/-- A genuine abelian Dedekind product containing the chosen primitive
Dirichlet factor. The field is supplied, not asserted to satisfy RH. -/
structure AbelianDirichletProduct {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : Type) [Field K] [NumberField K] where
  continuation : DedekindContinuation K
  count : ℕ
  factors : Fin count → PrimitiveDirichletFactor
  contains : ∃ i, (factors i).value = DirichletCharacter.LFunction χ
  product_identity : ∀ ρ : ℂ, InCriticalStrip ρ →
    continuation.value ρ = ∏ i : Fin count, (factors i).value ρ

/-- Classical cyclotomic factorization, pending literal native realization.
Instances are carried explicitly to avoid assuming an all-field theorem. -/
def CyclotomicFactorizationSupply : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∃ (K : Type) (f : Field K) (nf : @NumberField K f),
      letI : Field K := f
      letI : NumberField K := nf
      AbelianOverQ K ∧ Nonempty (AbelianDirichletProduct χ K)

end TheEndOfRH
