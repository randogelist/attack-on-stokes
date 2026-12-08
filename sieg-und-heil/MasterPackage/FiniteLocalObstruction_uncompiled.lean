import MasterPackage.FiniteAdmissibilityAssemblyV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalObstruction

open ChallengerDefinitions

/-!
# V34 finite local eligibility assembly — UNCOMPILED

The primitive-root control and global admissibility equivalence now live in
separate micro-ribs.  This historical facade contains only the finite
eligibility carrier and its transport from global admissibility.

It imports neither V32 nor V33.  No native work-pass, certification,
database-admission, or theorem-binary-publication claim is attached.
-/

/-- Eligibility expressed by structural data and finitely many local checks. -/
def FiniteEligibleCheck (S : FiniteAffineSystem) : Prop :=
  S.Nonempty ∧ S.PositiveSlopes ∧ PrimitiveForms S ∧
    SmallPrimeAdmissibility S

/-- Eligibility is equivalent to its completely finite local certificate. -/
theorem ELIGIBLE_IFF_FINITE_LOCAL_CHECK (S : FiniteAffineSystem) :
    S.Eligible ↔ FiniteEligibleCheck S := by
  constructor
  · rintro ⟨hNonempty, hSlopes, hAdmissible⟩
    obtain ⟨hPrimitive, hSmall⟩ :=
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mp hAdmissible
    exact ⟨hNonempty, hSlopes, hPrimitive, hSmall⟩
  · rintro ⟨hNonempty, hSlopes, hPrimitive, hSmall⟩
    exact ⟨hNonempty, hSlopes,
      (ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_PRIMES S).mpr
        ⟨hPrimitive, hSmall⟩⟩

#print axioms MasterPackage.FiniteLocalObstruction.ELIGIBLE_IFF_FINITE_LOCAL_CHECK

end MasterPackage.FiniteLocalObstruction
