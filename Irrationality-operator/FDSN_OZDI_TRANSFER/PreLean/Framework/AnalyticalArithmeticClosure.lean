import FDSN_OZDI_PRIME_LIFT.Equivalence
import FDSN_OZDI_TRANSFER.PreLean.AX_main
import FDSN_OZDI_TRANSFER.PreLean.Framework.FDSP2PrimeRowSlice
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter
import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentInterchange
import FDSN_OZDI_TRANSFER.PreLean.Framework.MomentPrimeRecovery

/-!
# OZDI analytical-arithmetic closure — PreLean parent checkpoint

This module makes the framework convergence node explicit.

Inputs:
* classical RH and cofinal QQRH, retained as analytical/scale interfaces;
* the exact FDSP2 mixed-jet prime-row theorem, restricted to the OZDI index slice;
* FDSN prime derivation and extraction, imported through FDSN_OZDI_PRIME_LIFT;
* principal AHVRPNT reconstruction, whose exact source theorem is recorded
  in the companion specification and still needs package attachment.

Output:
* the canonical P-functional BoundaryBounded receiver;
* then FunctionalAnnihilation and numerical OZDI via the existing receiver.

No P-admission, BoundaryBounded, FunctionalAnnihilation or OZDI statement
is postulated as a CX. The synthesis proposition below is the open parent
theorem to be derived from the analytical/spectral/arithmetic sources.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure

open CX01OZDI
open FDSNOZDIPrimeLift
open NumberTheory.FrontdoorSpecialisation2.Hyper
open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.FDSP2PrimeRowSlice
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

/-- All named framework inputs for the parent closure.

The selected FDSP2 rows are obtained by restricting the existing theorem
FDSN_ARITHMETICS_FDSP2_PRIME_ROWS to h=2k+3, fixed t₀>0, m=m and l=0.
The common-factor identity to the ordinary OZDI rows remains explicit.
FDSN's prime derivation and its identity with the P-functional coefficient
are imported source theorems.
AHVRPNT principal reconstruction is a source theorem to be consumed in
the proof of the synthesis target, not a conjectural premise here.
-/
structure Inputs where
  classicalRH : ClassicalRH
  cofinalQQRH : CofinalQQRH
  base : ℕ
  parameter : ℝ
  code : ℕ → ℕ
  base_ge_two : 2 ≤ base
  code_admissible : Admissible base parameter code
  dilation : ℝ
  dilation_pos : 0 < dilation
  selectedSliceIdentity :
    SelectedSliceWeightIdentity base code dilation

/-- The AHVR moment reconstruction is obtained from the two
separate finite-sum obligations carried by the framework input. -/
theorem pointwise_moment_reconstruction (I : Inputs) :
    PGradientPointwiseTermIdentity :=
  pointwiseIdentity_of_rowIdentities
    singleRowTermIdentity_derived predecessorCoefficientIdentity_derived

theorem moment_reconstruction (I : Inputs) :
    PGradientMomentReconstruction canonicalPrincipalMomentData :=
  pGradientMomentReconstruction_of_finite_interchange
    canonicalPrincipalMomentData (pointwise_moment_reconstruction I)
    (finiteMomentFubini_of_summability principalMomentSummability_derived)

/-- The moment-admission output required from one complete framework
input package. Its Inputs fields include classical RH and cofinal QQRH;
the synthesis proof must use those conditions to establish this relation
annihilation statement. -/
def MomentAdmissionFromFrameworkInputs (I : Inputs) : Prop :=
  I.classicalRH → I.cofinalQQRH →
    ∀ P : Poly, Relation P →
      ∀ s : ℂ, 1 < s.re →
        pGradientMomentCombination canonicalPrincipalMomentData P s = 0

/-- The actual parent checkpoint: each RH/cofinal-QQRH framework input
package must establish relation-sensitive annihilation of the canonical
principal P-gradient moment transform. -/
def OZDI_ANALYTICAL_ARITHMETIC_CLOSURE : Prop :=
  ∀ I : Inputs, MomentAdmissionFromFrameworkInputs I

/-- Stronger optional boundary formulation of the same parent task. -/
def OZDI_BOUNDARY_CLOSURE : Prop :=
  ∀ I : Inputs, BoundaryBounded

/-- The alternative moment-admission receiver: the derived
principal moment reconstruction, relation-sensitive moment annihilation,
and the selected FDSP2/FDSN prime rows imply OZDI by Dirichlet coefficient
uniqueness. This is the direct downstream P-admission route. -/
theorem ozdi_of_moment_admission
    (I : Inputs)
    (hAdmission : MomentAdmissionFromFrameworkInputs I) :
    _root_.OZDI.Statement :=
  ozdi_of_relation_moment_admission
    (ozdi_prime_rows_independent_of_fdsp2_slice
      I.base I.parameter I.code I.base_ge_two I.code_admissible
      I.dilation I.dilation_pos I.selectedSliceIdentity)
    canonicalPrincipalMomentData
    (moment_reconstruction I)
    (hAdmission I.classicalRH I.cofinalQQRH)

/-- Boundary boundedness implies annihilation through the existing
summability and scaled-boundary recovery theorems. -/
theorem functionalAnnihilation_of_boundaryBounded
    (hBoundary : BoundaryBounded) :
    FunctionalAnnihilation := by
  intro p hp z
  have hcoeff : ∀ n : ℕ, coefficient p n = 0 := by
    intro n
    exact coefficient_zero_of_bounded
      boundary_estimate_derived summability_derived
      hBoundary p hp n
  unfold PFunctional
  simp [hcoeff]

/-- The larger analytical-arithmetic checkpoint feeds the already
existing numerical P-functional receiver. -/
theorem ozdi_of_analytical_arithmetic_closure
    (hClosure : OZDI_ANALYTICAL_ARITHMETIC_CLOSURE)
    (I : Inputs) :
    _root_.OZDI.Statement :=
  ozdi_of_moment_admission I (hClosure I)

/-- The optional boundary route also feeds the passed PFA/OZDI receiver. -/
theorem ozdi_of_boundary_closure
    (hClosure : OZDI_BOUNDARY_CLOSURE)
    (I : Inputs) :
    _root_.OZDI.Statement :=
  (FDSNOZDITransfer.PreLean.ozdi_iff_functionalAnnihilation).2
    (functionalAnnihilation_of_boundaryBounded (hClosure I))

/-- The FDSP2/FDSN arithmetic witness is exposed separately from the
spectral synthesis obligation. -/
theorem selected_deformed_prime_rows
    (I : Inputs) :
    LinearIndependent ℂ
      (fun i (p : Nat.Primes) =>
        twistedRow untwisted I.base I.code
          (ozdiJetRow I.dilation I.dilation_pos i) p.val) :=
  fdsp2_ozdi_deformed_rows_independent
    I.base I.parameter I.code I.base_ge_two I.code_admissible
    I.dilation I.dilation_pos

/-- The selected FDSP2 slice transfers to the ordinary OZDI prime rows
once the exact common-factor coefficient identity is discharged. -/
theorem selected_prime_rows
    (I : Inputs) :
    PrimeRowsIndependent :=
  ozdi_prime_rows_independent_of_fdsp2_slice
    I.base I.parameter I.code I.base_ge_two I.code_admissible
    I.dilation I.dilation_pos I.selectedSliceIdentity

#check fdsp2_ozdi_deformed_rows_independent
#check ozdi_prime_rows_independent_of_fdsp2_slice
#check Inputs
#check MomentAdmissionFromFrameworkInputs
#check OZDI_ANALYTICAL_ARITHMETIC_CLOSURE
#check OZDI_BOUNDARY_CLOSURE
#check functionalAnnihilation_of_boundaryBounded
#check ozdi_of_analytical_arithmetic_closure
#check ozdi_of_boundary_closure
#check selected_prime_rows
#check ozdi_of_moment_admission
#check FDSNOZDIPrimeLift.primeDerivation_eq_ozdiCoefficient

#print axioms linearIndependent_of_common_prime_factor
#print axioms fdsp2_ozdi_deformed_rows_independent
#print axioms ozdi_prime_rows_independent_of_fdsp2_slice
#print axioms functionalAnnihilation_of_boundaryBounded
#print axioms ozdi_of_moment_admission
#print axioms ozdi_of_analytical_arithmetic_closure
#print axioms ozdi_of_boundary_closure

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure
