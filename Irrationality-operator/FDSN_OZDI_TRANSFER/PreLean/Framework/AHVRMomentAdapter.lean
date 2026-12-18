import Mathlib.NumberTheory.LSeries.Dirichlet
import FDSN_OZDI_TRANSFER.PreLean.Spine.StructuralEquivalence

/-!
# P-gradient / principal AHVR prime-power moment adapter

This module makes the exact common arithmetic object explicit:
the von-Mangoldt Dirichlet transform of the P-functional coefficient
sequence.

The AHVR moment family is an external source donor. This module records
the abstract Dirichlet-series law required of its instance; actual
identification with the imported AHVR declaration remains an integration
obligation. Weak convergence of the zero-counting measure is not identified
with P-admission.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

open CX01OZDI

/-- Abstract principal logarithmic moment data with the exact Dirichlet
series law needed by the adapter. The intended source instance is
AHVR.PrimeReconstruction.primePowerMoment (1 : DirichletCharacter ℂ 1),
but the external AHVR package has not yet been imported here. This
structure alone does not certify that source identification. -/
structure PrincipalAHVRMomentData where
  moment : ℕ → ℂ → ℂ
  moment_eq_dirichlet : ∀ r : ℕ, ∀ s : ℂ, 1 < s.re →
    moment r s =
      ∑' n : ℕ,
        LSeries.term
          (fun n => Complex.log (n : ℂ) ^ r *
            (ArithmeticFunction.vonMangoldt n : ℂ)) s n

/-- Canonical principal logarithmic prime-power moments, defined directly
by their absolutely convergent von-Mangoldt Dirichlet series. This is the
ordinary arithmetic moment family; the AHVRPNT source theorem later
identifies its Taylor/zero-measure response with the principal spectral
reconstruction. -/
def canonicalPrincipalMomentData : PrincipalAHVRMomentData where
  moment r s :=
    ∑' n : ℕ,
      LSeries.term
        (fun n => Complex.log (n : ℂ) ^ r *
          (ArithmeticFunction.vonMangoldt n : ℂ)) s n
  moment_eq_dirichlet := by
    intro r s hs
    rfl

/-- The P-gradient Dirichlet transform, written directly from the
canonical P-functional coefficients. The n=0 term is harmless because
von Mangoldt(0)=0. -/
def pGradientDirichletCoeff (P : Poly) : ℕ → ℂ :=
  fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
    coefficient P (n - 1)

/-- The P-gradient Dirichlet transform, written as the L-series of its
canonical von-Mangoldt coefficient sequence. -/
def pGradientVonMangoldtTransform (P : Poly) (s : ℂ) : ℂ :=
  LSeries (pGradientDirichletCoeff P) s

/-- Finite linear combination of principal logarithmic moments. The
sign converts log^r into (-log)^r; the shift 2*k+3 is the OZDI
coordinate abscissa. -/
def pGradientMomentCombination
    (D : PrincipalAHVRMomentData) (P : Poly) (s : ℂ) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i * ((-1 : ℂ) ^ i.2) *
      D.moment i.2 (s + (2 * i.1 + 3 : ℕ))

/-- Exact transform adapter: the finite combination of principal AHVR
moments equals the von-Mangoldt Dirichlet transform of the P-functional
coefficient sequence throughout the absolute-convergence half-plane. -/
def PGradientMomentReconstruction
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ P : Poly, ∀ s : ℂ, 1 < s.re →
    pGradientMomentCombination D P s =
      pGradientVonMangoldtTransform P s

/-- Relation-sensitive moment annihilation. This is the actual admission
content: a numerical relation must force the entire P-gradient moment
transform to vanish on an open half-plane. It is not supplied by the
AHVR moment identity alone. -/
def RelationImpliesMomentAnnihilation
    (D : PrincipalAHVRMomentData) : Prop :=
  ∀ P : Poly, Relation P →
    ∀ s : ℂ, 1 < s.re →
      pGradientMomentCombination D P s = 0

/-- The transform vanishes on the convergence half-plane once the
relation-sensitive moment admission is established. -/
theorem transform_zero_of_relation_moment_admission
    (D : PrincipalAHVRMomentData)
    (hReconstruction : PGradientMomentReconstruction D)
    (hAdmission : RelationImpliesMomentAnnihilation D) :
    ∀ P : Poly, Relation P →
      ∀ s : ℂ, 1 < s.re →
        pGradientVonMangoldtTransform P s = 0 := by
  intro P hP s hs
  rw [← hReconstruction P s hs]
  exact hAdmission P hP s hs

#check PrincipalAHVRMomentData
#check pGradientDirichletCoeff
#check pGradientVonMangoldtTransform
#check pGradientMomentCombination
#check PGradientMomentReconstruction
#check RelationImpliesMomentAnnihilation
#check transform_zero_of_relation_moment_admission

#print axioms transform_zero_of_relation_moment_admission

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
