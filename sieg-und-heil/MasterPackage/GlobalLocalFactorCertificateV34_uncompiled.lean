import MasterPackage.FiniteLocalFactorCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.GlobalLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34
open FiniteLocalFactorCertificateV34

/-!
# V34 global local-factor admissibility normal form — UNCOMPILED

At each prime, strict positivity of the affine singular factor is exactly the
existence of an avoiding residue. Consequently global admissibility is
identical to prime-by-prime positivity of the literal Euler factors.

Primitivity then reduces this infinite positivity condition to the finite set
of primes at most the number of forms. No infinite-product convergence is used
in this file. It imports neither V32 nor V33 and remains source-only pending an
exact native audit.
-/

/-- Strict positivity at every prime Euler factor. -/
def AllPrimeFactorPositivity (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → 0 < S.singularFactor p

/-- Strict positivity at every index; nonprime factors are definitionally one. -/
def AllLocalFactorPositivity (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, 0 < S.singularFactor p

/-- Global admissibility is exactly prime-by-prime local-factor positivity. -/
theorem ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    S.Admissible ↔ AllPrimeFactorPositivity S := by
  constructor
  · intro hAdm p hp
    apply (singularFactor_pos_iff_localRootCount_lt S p hp).2
    exact (localRootCount_lt_iff_exists_avoiding_residue S p).2
      (hAdm p hp)
  · intro hPos p hp
    apply (localRootCount_lt_iff_exists_avoiding_residue S p).1
    exact (singularFactor_pos_iff_localRootCount_lt S p hp).1
      (hPos p hp)

/-- Prime-only positivity and positivity of the full totalized factor sequence coincide. -/
theorem ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    AllPrimeFactorPositivity S ↔ AllLocalFactorPositivity S := by
  constructor
  · intro h p
    by_cases hp : p.Prime
    · exact h p hp
    · simp [FiniteAffineSystem.singularFactor, hp]
  · intro h p _hp
    exact h p

/-- Global admissibility is also positivity of every literal local factor. -/
theorem ADMISSIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    S.Admissible ↔ AllLocalFactorPositivity S :=
  (ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY S).trans
    (ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY S)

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

#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ADMISSIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_PRIMITIVE_AND_SMALL_FACTORS
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ELIGIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY

end MasterPackage.GlobalLocalFactorCertificateV34
