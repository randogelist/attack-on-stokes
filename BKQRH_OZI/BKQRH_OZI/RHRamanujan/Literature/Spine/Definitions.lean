import BKQRH_OZI.RHRamanujan.Spine.Definitions

set_option autoImplicit false
noncomputable section

namespace BKQ.RHRamanujan.Literature

universe u v w

/-!
The literature generalized Ramanujan--Petersson conjecture states that,
for every number field K and every unitary cuspidal automorphic
representation of GL_n(A_K), all local components are tempered.

The number-field quantification below uses Mathlib. The automorphic
representation, all-place and local-temperedness types/predicate are a
typed interface, not a reconstruction of automorphic representation theory.
To interpret this interface as literal GRC, a provider must identify its
carriers with ALL unitary cuspidal GL_n representations and ALL places
(including ramified and archimedean places), and its predicate with
genuine local temperedness. No such coverage theorem is asserted here.

In particular, arbitrary Satake data, arbitrary matrices and BKQR data
are not declared to be automorphic representations.
-/

/-- Typed interface for the classical automorphic domain of GRC. -/
structure AutomorphicGRCInterface where
  unitaryCuspidalRep :
    ∀ (K : Type u) [Field K] [NumberField K], ℕ → Type v
  place :
    ∀ (K : Type u) [Field K] [NumberField K], Type w
  isTempered :
    ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ),
      unitaryCuspidalRep K n → place K → Prop

/-- All-place generalized Ramanujan, relative to the explicit
automorphic interface. Not an asserted theorem or a global axiom. -/
def CX_GRC (A : AutomorphicGRCInterface.{u, v, w}) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ), 1 ≤ n →
    ∀ (pi : A.unitaryCuspidalRep K n) (p : A.place K),
      A.isTempered K n pi p

/-- Literal classical Mathlib RH, inherited from the previous capstone. -/
abbrev CX_RH : Prop := RHZeta

/-- Frozen project conjectural equivalence, version 1.2 of the BKQRH
dossier. This is a proposition to be supplied as an explicit theorem
argument; it is not derived from automorphic theory in this package. -/
def CX_GR (A : AutomorphicGRCInterface.{u, v, w})
    (D : CanonicalBKQRData) : Prop :=
  CX_GRC A ↔ RAM_BKQR D

end BKQ.RHRamanujan.Literature
