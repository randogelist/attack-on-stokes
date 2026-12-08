import MasterPackage.FiniteLocalFactorPositivityEquivalenceV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34

/-!
# V34 finite local-factor certificate — UNCOMPILED

The prime-local positivity/root-count equivalence now lives in the separate
`FiniteLocalFactorPositivityEquivalenceV34_uncompiled` micro-rib.  This
historical module retains only the global admissibility and eligibility
assembly, preserving all public declaration names used by the later factor and
Boolean certificate layers.

The module imports neither V32 nor V33 and remains source-only pending an exact
native audit.
-/

/-- Global admissibility is primitive coefficients plus finitely many positive factors. -/
theorem ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    S.Admissible ↔ PrimitiveForms S ∧ SmallPrimeFactorPositivity S := by
  constructor
  · intro h
    have hRoot :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS S).1 h
    exact ⟨hRoot.1,
      (SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY S).1 hRoot.2⟩
  · rintro ⟨hPrimitive, hFactor⟩
    apply (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_ROOT_COUNTS S).2
    exact ⟨hPrimitive,
      (SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY S).2 hFactor⟩

/-- Eligibility expressed by finite coefficient and local-factor data. -/
def FiniteFactorEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeFactorPositivity S

/-- Exact finite local-factor certificate for eligibility. -/
theorem ELIGIBLE_IFF_FINITE_FACTOR_CHECK
    (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteFactorEligibleCheck S := by
  constructor
  · rintro ⟨hNonempty, hSlopes, hAdm⟩
    obtain ⟨hPrimitive, hFactor⟩ :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY S).1 hAdm
    exact ⟨hNonempty, hSlopes, hPrimitive, hFactor⟩
  · rintro ⟨hNonempty, hSlopes, hPrimitive, hFactor⟩
    exact ⟨hNonempty, hSlopes,
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY S).2
        ⟨hPrimitive, hFactor⟩⟩

/-- Root-count and positive-factor eligibility certificates are interchangeable. -/
theorem FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK
    (S : FiniteAffineSystem) :
    FiniteRootCountEligibleCheck S ↔ FiniteFactorEligibleCheck S :=
  (ELIGIBLE_IFF_FINITE_ROOT_COUNT_CHECK S).symm.trans
    (ELIGIBLE_IFF_FINITE_FACTOR_CHECK S)

#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ELIGIBLE_IFF_FINITE_FACTOR_CHECK
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK

end MasterPackage.FiniteLocalFactorCertificateV34
