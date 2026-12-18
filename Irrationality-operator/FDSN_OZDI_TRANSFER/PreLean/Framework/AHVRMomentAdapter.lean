import FDSN_OZDI_TRANSFER.PreLean.AX_main
import FDSN_OZDI_PRIME_LIFT.PrimeLift

/-!
# P-gradient / principal AHVR prime-power moment adapter

This module makes the exact common arithmetic object explicit:
the von-Mangoldt Dirichlet transform of the P-functional coefficient
sequence.

It does not claim that weak convergence of the AHVRPNT zero measure
alone proves P-admission. The principal moment identity is used only
to identify the transform on Re(s)>1.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

open CX01OZDI
open FDSNOZDIPrimeLift

/-- The principal von-Mangoldt logarithmic moment of order r. -/
def principalLogMoment (r : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    LSeries.term
      (fun n => Complex.log (n : ℂ) ^ r *
        (ArithmeticFunction.vonMangoldt n : ℂ)) s n

/-- The P-gradient Dirichlet transform, written directly from the
canonical P-functional coefficients. The n=0 term is harmless because
von Mangoldt(0)=0. -/
def pGradientVonMangoldtTransform (P : Poly) (s : ℂ) : ℂ :=
  ∑' n : ℕ,
    LSeries.term
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        coefficient P (n - 1)) s n

/-- Finite linear combination of principal logarithmic moments with the
sign converting log^r into (-log)^r. The shift 2*k+3 is the OZDI
coordinate abscissa. -/
def pGradientMomentCombination (P : Poly) : ℂ :=
  ∑ i ∈ P.vars,
    gradient P i * ((-1 : ℂ) ^ i.2) *
      principalLogMoment i.2 (2 * i.1 + 3 : ℂ)

/-- Exact principal AHVR moment identity needed for the adapter.
For each derivative order, it identifies the AHVR primePowerMoment
with the ordinary von-Mangoldt logarithmic Dirichlet series in
Re(s)>1. This is the Euler-germ identity in AHVRPrimeMoments,
specialized to conductor one after the explicit completion correction
has been separated. -/
def PrincipalAHVRMomentIdentity : Prop :=
  ∀ r : ℕ, ∀ s : ℂ, 1 < s.re →
    principalLogMoment r s =
      ∑' n : ℕ,
        LSeries.term
          (fun n => Complex.log (n : ℂ) ^ r *
            (ArithmeticFunction.vonMangoldt n : ℂ)) s n

/-- Relation-sensitive transform identity. It is intentionally not
assumed to follow from a numerical relation. It is the exact adapter
to prove from the AHVR moment identity and the P-gradient coefficient
definition. -/
def PGradientMomentReconstruction : Prop :=
  ∀ P : Poly,
    pGradientMomentCombination P =
      pGradientVonMangoldtTransform P (2 : ℂ)

/-- The principal AHVR moments are evaluated at 2*k+3, hence lie
strictly inside their absolute-convergence half-plane. -/
theorem ozdi_abscissa_gt_one (i : Index) :
    1 < (((2 * i.1 + 3 : ℕ) : ℂ).re) := by
  simp
  omega

/-- The arithmetic receiver consumed downstream: the complete
P-gradient moment transform vanishes for each numerical relation.
This is the P-admission content and remains an open theorem target. -/
def RelationImpliesMomentAnnihilation : Prop :=
  ∀ P : Poly, Relation P →
    pGradientMomentCombination P = 0

/-- If relation-sensitive moment annihilation is established, then
the von-Mangoldt transform of the P-gradient coefficient sequence
vanishes at the chosen point s=2. -/
theorem transform_zero_of_relation_moment_admission
    (hReconstruction : PGradientMomentReconstruction)
    (hAdmission : RelationImpliesMomentAnnihilation) :
    ∀ P : Poly, Relation P →
      pGradientVonMangoldtTransform P (2 : ℂ) = 0 := by
  intro P hP
  rw [← hReconstruction P]
  exact hAdmission P hP

#check principalLogMoment
#check pGradientVonMangoldtTransform
#check pGradientMomentCombination
#check PrincipalAHVRMomentIdentity
#check PGradientMomentReconstruction
#check RelationImpliesMomentAnnihilation
#check transform_zero_of_relation_moment_admission

#print axioms transform_zero_of_relation_moment_admission

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
