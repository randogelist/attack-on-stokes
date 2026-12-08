import MasterPackage.FiniteRootCountCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34

/-!
# V34 finite local-factor certificate — UNCOMPILED

At a prime `p`, the denominator in the affine singular factor is strictly
positive.  Therefore the local Euler factor is positive exactly when the
killed-residue count is strictly below `p`.

This converts the finite root-count admissibility certificate into finitely
many strict local-factor inequalities.  The file imports neither V32 nor V33
and remains source-only pending an exact native audit.
-/

/-- At a prime, positivity of the local factor is exactly the missing-residue condition. -/
theorem singularFactor_pos_iff_localRootCount_lt
    (S : FiniteAffineSystem) (p : ℕ) (hp : p.Prime) :
    0 < S.singularFactor p ↔ S.localRootCount p < p := by
  unfold FiniteAffineSystem.singularFactor
  rw [if_pos hp]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hbase : 0 < 1 - 1 / (p : ℝ) := by
    apply sub_pos.mpr
    exact (div_lt_one hp0).2 (by exact_mod_cast hp.one_lt)
  have hden : 0 < (1 - 1 / (p : ℝ)) ^ S.forms.card :=
    pow_pos hbase _
  constructor
  · intro hFactor
    have hnum :
        0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) := by
      rcases (div_pos_iff.mp hFactor) with hpos | hneg
      · exact hpos.1
      · exfalso
        linarith
    have hrootReal : (S.localRootCount p : ℝ) < (p : ℝ) :=
      (div_lt_one hp0).mp (sub_pos.mp hnum)
    exact_mod_cast hrootReal
  · intro hroot
    have hrootReal : (S.localRootCount p : ℝ) < (p : ℝ) := by
      exact_mod_cast hroot
    have hnum :
        0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) :=
      sub_pos.mpr ((div_lt_one hp0).2 hrootReal)
    exact div_pos hnum hden

/-- The finite list of local-factor positivity checks below the automatic range. -/
def SmallPrimeFactorPositivity (S : FiniteAffineSystem) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ S.forms.card → 0 < S.singularFactor p

/-- Root-count and local-factor formulations of the finite checks coincide. -/
theorem SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY
    (S : FiniteAffineSystem) :
    SmallPrimeRootCountCheck S ↔ SmallPrimeFactorPositivity S := by
  constructor
  · intro h p hp hpcard
    exact (singularFactor_pos_iff_localRootCount_lt S p hp).2
      (h p hp hpcard)
  · intro h p hp hpcard
    exact (singularFactor_pos_iff_localRootCount_lt S p hp).1
      (h p hp hpcard)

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

#print axioms MasterPackage.FiniteLocalFactorCertificateV34.singularFactor_pos_iff_localRootCount_lt
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ADMISSIBLE_IFF_PRIMITIVE_AND_SMALL_FACTOR_POSITIVITY
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.ELIGIBLE_IFF_FINITE_FACTOR_CHECK
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.FINITE_ROOT_COUNT_CHECK_IFF_FINITE_FACTOR_CHECK

end MasterPackage.FiniteLocalFactorCertificateV34
