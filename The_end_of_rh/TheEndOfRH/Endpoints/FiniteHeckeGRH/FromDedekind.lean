import TheEndOfRH.Endpoints.FiniteHeckeGRH.Statement
import TheEndOfRH.Endpoints.DedekindRH.Statement
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace TheEndOfRH

/-- AX11: the arithmetic input is the Euler identity in its domain of
absolute convergence. The field is an actual number field. No RH or
zero-line implication is a field of this structure. -/
structure HeckeEulerFactorization
    (H : StripLFamily) (L : H.Object)
    (K : Type) [Field K] [NumberField K] where
  count : ℕ
  factors : Fin count → H.Object
  contains : ∃ i, factors i = L
  euler_identity : ∀ s : ℂ, 1 < s.re →
    NumberField.dedekindZeta K s = ∏ i : Fin count, H.value (factors i) s

/-- Classical analytic continuation of the finite-order Hecke factors.
Only holomorphy off the possible pole at one is required here. -/
def HeckePuncturedHolomorphy (H : StripLFamily) : Prop :=
  ∀ L : H.Object, DifferentiableOn ℂ (H.value L) ({1}ᶜ : Set ℂ)

/-- Actual class-field realization: every admitted factor occurs in a
finite abelian-extension Dedekind product. The theorem below only needs
the resulting Euler identity; the class-field construction is separate. -/
def HeckeEulerFactorizationSupply (H : StripLFamily) : Prop :=
  ∀ L : H.Object, ∃ (K : Type) (f : Field K) (nf : @NumberField K f),
    Nonempty (@HeckeEulerFactorization H L K f nf)

/-- The finite product itself constructs a genuine Dedekind continuation.
In particular, no extra strip product identity or arbitrary represented
Dedekind zero predicate is needed. -/
def HeckeEulerFactorization.continuation
    {H : StripLFamily} {L : H.Object}
    {K : Type} [Field K] [NumberField K]
    (P : HeckeEulerFactorization H L K)
    (hol : HeckePuncturedHolomorphy H) : DedekindContinuation K where
  value := fun s => ∏ i : Fin P.count, H.value (P.factors i) s
  holomorphic := by
    exact DifferentiableOn.fun_finsetProd
      (fun i _ => hol (P.factors i))
  euler_agreement := fun s hs => (P.euler_identity s hs).symm

/-- The factor inclusion gives a zero of a literal Dedekind continuation,
with no cancellation because the factors are holomorphic in the strip. -/
theorem HECKE_ZERO_OF_LITERAL_DEDEKIND_PRODUCT
    {H : StripLFamily} {L : H.Object}
    {K : Type} [Field K] [NumberField K]
    (P : HeckeEulerFactorization H L K)
    (hol : HeckePuncturedHolomorphy H)
    (ρ : ℂ) (hz : H.value L ρ = 0) :
    (P.continuation hol).value ρ = 0 := by
  obtain ⟨i, hi⟩ := P.contains
  change (∏ j : Fin P.count, H.value (P.factors j) ρ) = 0
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi]
  exact hz

/-- Downward transport from literal all-field Dedekind RH, not merely
an abstract selected-family predicate. The exact Euler factorization
and analytic holomorphy remain explicit classical realization inputs. -/
theorem ALL_FIELD_DEDEKIND_TO_FINITE_HECKE
    (H : StripLFamily)
    (hol : HeckePuncturedHolomorphy H)
    (S : HeckeEulerFactorizationSupply H)
    (h : ALL_FIELD_DEDEKIND_RH) : FINITE_HECKE_GRH H := by
  intro L ρ hz
  change InCriticalStrip ρ ∧ H.value L ρ = 0 at hz
  obtain ⟨K, f, nf, ⟨P⟩⟩ := S L
  letI : Field K := f
  letI : NumberField K := nf
  have hK : DedekindFieldRH K := h K
  exact hK.2 (P.continuation hol) ρ hz.1
    (HECKE_ZERO_OF_LITERAL_DEDEKIND_PRODUCT P hol ρ hz.2)

end TheEndOfRH
