import MasterPackage.FiniteRootCountCertificateV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.FiniteLocalFactorCertificateV34

open ChallengerDefinitions
open FiniteLocalObstruction
open FiniteRootCountCertificateV34

/-!
# V34 finite local-factor positivity equivalence — UNCOMPILED

At a prime `p`, the denominator in the affine singular factor is strictly
positive.  This micro-rib isolates the exact equivalence between positivity of
the literal local factor and the strict root-count inequality, followed only by
its bounded small-prime transport.

The global admissibility and eligibility assembly remains in the historical
`FiniteLocalFactorCertificateV34_uncompiled` facade.  This module imports
neither V32 nor V33 and carries no native work-pass or certification claim.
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
      · exact False.elim ((not_lt_of_ge hden.le) hneg.2)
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

#print axioms MasterPackage.FiniteLocalFactorCertificateV34.singularFactor_pos_iff_localRootCount_lt
#print axioms MasterPackage.FiniteLocalFactorCertificateV34.SMALL_PRIME_ROOT_COUNT_IFF_FACTOR_POSITIVITY

end MasterPackage.FiniteLocalFactorCertificateV34
