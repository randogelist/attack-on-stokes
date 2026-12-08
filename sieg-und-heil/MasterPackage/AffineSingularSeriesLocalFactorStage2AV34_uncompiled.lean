import MasterPackage.GlobalLocalFactorCertificateV34_uncompiled
import MasterPackage.AffineLargePrimeFactorBoundsV34_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.AffineSingularSeriesLocalFactorStage2AV34

open ChallengerDefinitions
open AffinePrimitiveLocalArithmeticV34
open FiniteRootCountCertificateV34
open GlobalLocalFactorCertificateV34

/-!
# V34 Stage 2A: local singular-factor estimates — UNCOMPILED FACADE

The Stage 2A proof is now divided into exact diagnostic ribs:

* finite local-factor positivity is inherited from the Stage 1E--1G chain;
* the two Bernoulli inequalities live in `AffineBernoulliBoundsV34_uncompiled`;
* the one-sided large-prime estimates live in
  `AffineLargePrimeFactorBoundsV34_uncompiled`;
* this facade adds only the absolute-value assembly.

The historical namespace and theorem names are preserved.  The path imports
neither V32 nor V33.  No native work-pass, certification, database-admission,
or binary-publication claim is attached.
-/

/-- Admissibility leaves at least one residue un-killed at every prime. -/
theorem localRootCount_lt_prime
    (S : FiniteAffineSystem) (hAdm : S.Admissible)
    (p : ℕ) (hp : p.Prime) :
    S.localRootCount p < p :=
  (localRootCount_lt_iff_exists_avoiding_residue S p).2
    (hAdm p hp)

/-- Every local factor of an admissible affine system is strictly positive. -/
theorem singularFactor_pos
    (S : FiniteAffineSystem) (hAdm : S.Admissible) (p : ℕ) :
    0 < S.singularFactor p :=
  ((ADMISSIBLE_IFF_ALL_LOCAL_FACTOR_POSITIVITY S).1 hAdm) p

/-- Absolute local-factor deviation is inverse-square beyond a finite head. -/
theorem singularFactor_abs_defect_of_large
    (S : FiniteAffineSystem) (hEligible : S.Eligible)
    (p : ℕ) (hLarge : affineEnvelopeCoefficientV34 S ^ 2 < p) :
    |S.singularFactor p - 1| ≤
      ((S.forms.card : ℝ) ^ 2 * (2 : ℝ) ^ S.forms.card) /
        (p : ℝ) ^ 2 := by
  by_cases hp : p.Prime
  · have hle := singularFactor_le_one_of_large_prime
      S hEligible p hp hLarge
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact singularFactor_lower_defect_bound_of_large_prime
      S hEligible p hp hLarge
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp,
      sub_self, abs_zero]
    positivity

#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.localRootCount_lt_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_pos
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_ge_linear
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.one_sub_pow_le_quadratic
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_le_one_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_lower_defect_bound_of_large_prime
#print axioms MasterPackage.AffineSingularSeriesLocalFactorStage2AV34.singularFactor_abs_defect_of_large

end MasterPackage.AffineSingularSeriesLocalFactorStage2AV34
