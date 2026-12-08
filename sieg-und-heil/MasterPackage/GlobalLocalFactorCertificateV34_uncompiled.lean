import MasterPackage.GlobalLocalFactorPositivityEquivalenceV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.GlobalLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34
open FiniteLocalFactorCertificateV34

/-!
# V34 global local-factor admissibility normal form — UNCOMPILED

The exact admissibility/global-factor equivalence now lives in the separate
`GlobalLocalFactorPositivityEquivalenceV34_uncompiled` micro-rib.  This
historical module retains only the finite primitive/small-factor reduction and
the two eligibility assemblies, preserving the public namespace consumed by
the Boolean readout and finite-correlation layers.

No infinite-product convergence is used here.  The module imports neither V32
nor V33 and remains source-only pending an exact native audit.
-/

/-- Primitivity reduces global factor positivity to finitely many prime checks. -/
theorem ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
    (S : FiniteAffineSystem) :
    AllPrimeFactorPositivity S ↔
      PrimitiveForms S ∧ SmallPrimeFactorPositivity S :=
  (ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).symm.trans
    (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY S)

/-- Eligibility can be stated using positivity of all prime Euler factors. -/
theorem ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    S.Eligible ↔
      S.Nonempty ∧ S.PositiveSlopes ∧ AllPrimeFactorPositivity S := by
  constructor
  · rintro ⟨hNonempty, hSlopes, hAdm⟩
    exact ⟨hNonempty, hSlopes,
      (ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).1 hAdm⟩
  · rintro ⟨hNonempty, hSlopes, hPos⟩
    exact ⟨hNonempty, hSlopes,
      (ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).2 hPos⟩

/-- Eligibility can equivalently use positivity of the full local-factor sequence. -/
theorem ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    S.Eligible ↔
      S.Nonempty ∧ S.PositiveSlopes ∧ AllLocalFactorPositivity S := by
  constructor
  · intro hEligible
    obtain ⟨hNonempty, hSlopes, hPrime⟩ :=
      (ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).1 hEligible
    exact ⟨hNonempty, hSlopes,
      (ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY S).1
        hPrime⟩
  · rintro ⟨hNonempty, hSlopes, hLocal⟩
    apply (ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).2
    exact ⟨hNonempty, hSlopes,
      (ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY S).2
        hLocal⟩

#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY

end MasterPackage.GlobalLocalFactorCertificateV34
