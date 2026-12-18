import FDSN_OZDI_TRANSFER.PreLean.Spine.PrimePowerAdmission
import FDSN_OZDI_TRANSFER.PreLean.Framework.MomentPrimeRecovery

/-!
# Minimal explicit CX register for P-admission arithmetic closure

The canonical principal von-Mangoldt moment family is used here, rather
than an arbitrary moment family. Moment-to-prime coefficient recovery is
derived from the existing Dirichlet-series uniqueness source theorem.
Prime coefficient separation is derived from the exact FDSN prime-row
independence interface.

Only the relation-sensitive moment-annihilation bridge and the prime-row
linear-independence input remain conjectural in this branch.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.CXArithmeticRemainders

open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.PrimePowerMoments
open FDSNOZDITransfer.PreLean.PrimePowerAdmission
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSNOZDIPrimeLift
open CX01OZDI

/-- The concrete canonical logarithmic von-Mangoldt moment family. -/
def canonicalMomentFamily : PrincipalMomentFamily :=
  canonicalPrincipalMomentData.moment

/-- The finite-moment reconstruction is derived from the pointwise
L-series term identity and finite Fubini, both already established in
AHVRMomentInterchange. -/
theorem canonicalMomentReconstruction :
    PGradientMomentReconstruction canonicalPrincipalMomentData := by
  apply pGradientMomentReconstruction_of_finite_interchange
    canonicalPrincipalMomentData
  · exact pointwiseIdentity_of_rowIdentities
      singleRowTermIdentity_derived
      predecessorCoefficientIdentity_derived
  · exact finiteMomentFubini_of_summability
      principalMomentSummability_derived

/-- CX-PFA-01: classical RH, its derived cofinal QQRH scales, and the
finite arithmetic inputs annihilate every numerical relation's canonical
P-gradient logarithmic prime-power moment transform. -/
axiom cx_cofinalQQRH_to_canonical_moment_annihilation :
  CofinalQQRHToMomentAnnihilation canonicalMomentFamily

/-- Moment annihilation recovers the prime coefficients for the
canonical moment family. This is derived from the existing L-series
injectivity theorem, the proved finite-moment reconstruction, and
nonvanishing of von Mangoldt at primes. -/
theorem canonical_moment_annihilation_to_prime_coefficients :
    MomentAnnihilationToPrimeCoefficients canonicalMomentFamily := by
  intro P hP hMoment q hq
  have hAdmission : RelationImpliesMomentAnnihilation
      canonicalPrincipalMomentData := by
    intro P' hP' s hs
    have h := hMoment s
    simpa [gradientMomentTransform, canonicalMomentFamily,
      pGradientMomentCombination] using h
  have hDirichlet :=
    dirichletCoeff_zero_of_relation_moment_admission
      canonicalPrincipalMomentData canonicalMomentReconstruction
      hAdmission P hP hq.ne_zero
  have hLambda :
      (ArithmeticFunction.vonMangoldt q.val : ℂ) ≠ 0 := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime hq]
    exact_mod_cast
      (ne_of_gt (Real.log_pos (by exact_mod_cast hq.one_lt)))
  have hmul :
      (ArithmeticFunction.vonMangoldt q.val : ℂ) *
        coefficient P (q.val - 1) = 0 := by
    simpa [pGradientDirichletCoeff] using hDirichlet
  exact (mul_eq_zero.mp hmul).resolve_left hLambda

/-- CX-PFA-02: prime-row linear independence for the concrete OZDI
arithmetic rows. The broad coefficient-separation consequence is derived
from the existing prime-witness theorem, not postulated separately. -/
axiom cx_ozdi_prime_rows_independent :
  FDSNOZDIPrimeLift.PrimeRowsIndependent

/-- Prime-row independence implies the finite-support prime coefficient
separation required by the P-admission receiver. -/
theorem prime_coefficient_separation_of_prime_rows
    (hRows : FDSNOZDIPrimeLift.PrimeRowsIndependent) :
    PrimeCoefficientSeparation := by
  intro P hP hCoefficients i
  by_contra hi
  obtain ⟨q, hrow⟩ :=
    FDSNOZDIPrimeLift.exists_prime_nonzero_gradient_row
      hRows P ⟨i, hi⟩
  have hzero := hCoefficients q.val q.property
  have hrowCoefficient :=
    FDSNOZDIPrimeLift.coefficient_at_prime_predecessor P q
  exact hrow (hrowCoefficient.trans hzero)

#check canonicalMomentFamily
#check canonicalMomentReconstruction
#check cx_cofinalQQRH_to_canonical_moment_annihilation
#check canonical_moment_annihilation_to_prime_coefficients
#check cx_ozdi_prime_rows_independent
#check prime_coefficient_separation_of_prime_rows

#print axioms canonicalMomentReconstruction
#print axioms canonical_moment_annihilation_to_prime_coefficients
#print axioms prime_coefficient_separation_of_prime_rows

end FDSNOZDITransfer.PreLean.CXArithmeticRemainders
