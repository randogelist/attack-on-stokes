import MasterPackage.FiniteLocalFactorCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.GlobalLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteRootCountCertificateV34
open FiniteLocalFactorCertificateV34

/-!
# V34 global local-factor positivity equivalence — UNCOMPILED

This micro-rib isolates the exact global equivalence between affine
admissibility and positivity of the literal local Euler factors.  Nonprime
indices contribute the definitionally constant factor `1`, so prime-only and
all-index positivity coincide.

The finite primitive/small-factor reduction and eligibility assembly remain in
the historical `GlobalLocalFactorCertificateV34_uncompiled` facade.  The module
imports neither V32 nor V33 and carries no native work-pass or certification
claim.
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

#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ADMISSIBLE_IFF_ALL_PRIME_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ALL_PRIME_FACTOR_POSITIVITY_IFF_ALL_LOCAL_FACTOR_POSITIVITY
#print axioms MasterPackage.GlobalLocalFactorCertificateV34.ADMISSIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY

end MasterPackage.GlobalLocalFactorCertificateV34
